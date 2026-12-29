import SharpJoint

/-!
## Drift identification

The criticality assumption belongs to the *original* letters. We recover
the maximum of the diagonal drifts on each return product by using just
the zero path in the functional law of the iterated logarithm.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ℕ → E}
    {U : ℕ → V →L[ℝ] V} {B : Set (ℝ × E)} {d : ℝ}

theorem Bounds.drift (model : Bounds S U B) (walk : Strassen S)
    (rate : Tendsto (fun n : ℕ => cost U 0 n / n) atTop (𝓝 d)) :
    (∃ z, (d,z) ∈ B) ∧ ∀ p ∈ B, p.1 ≤ d := by
  obtain ⟨⟨a,z⟩,hz,hmax⟩ := Set.exists_max_image B Prod.fst model.finite model.nonempty
  change ∀ p ∈ B, p.1 ≤ a at hmax
  obtain ⟨r,hr,mesh⟩ := walk.line (show ‖(0:E)‖ ≤ 1 by simp)
  have fit := model.upper 0 r hr mesh a 0 (fun p hp => ⟨hmax p hp,by simp⟩)
  have sub := scale_sublinear.mono_right nhdsWithin_le_nhds
  have upper : d ≤ a := by
    have lim := (sub.const_add a).comp hr
    rw [add_zero] at lim
    apply le_of_tendsto_of_tendsto (rate.comp hr) lim
    filter_upwards [fit 1 one_pos, hr.eventually (eventually_gt_atTop 0)] with k hk pk
    have est := hk 0 (r k) (by simp)
    simp only [slope,zero_mul,add_zero,one_mul] at est
    simp only [Function.comp_apply,div_le_iff₀ (by positivity : 0 < (r k : ℝ)),add_mul,
      div_mul_cancel₀ _ (by positivity : (r k : ℝ) ≠ 0)]
    linarith
  obtain ⟨C,low⟩ := model.lower (a,z) hz
  have lower : a ≤ d := by
    have lim := (sub.const_mul (2*‖z‖)).const_sub a
    rw [mul_zero,sub_zero] at lim
    have high := rate.add ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at high
    apply le_of_tendsto_of_tendsto lim high
    filter_upwards [walk.bound 1 one_pos, scale_pos,eventually_gt_atTop 0] with n h pn hn
    have ineq := (abs_real_inner_le_norm (scaled S n n) z).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [scaled,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pn),
      inv_mul_le_iff₀ pn] at ineq
    have est := low n
    change n * a + ⟪S n,z⟫_ℝ ≤ _ at est
    simp only [← add_div,le_div_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,
      mul_assoc, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith only [est,ineq,neg_le_abs ⟪S n,z⟫_ℝ]
  rw [le_antisymm upper lower]
  exact ⟨⟨_,hz⟩, hmax⟩

theorem Returns.drift {T A : ℕ → V →L[ℝ] V} {t : ℕ → ℕ} {c : ℝ}
    (h : Returns T A t) (start : t 0 = 0) (mono : StrictMono t)
    (speed : Tendsto (fun n : ℕ => (t n : ℝ) / n) atTop (𝓝 c))
    (rate : Tendsto (fun n : ℕ => cost T 0 n / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => cost A 0 n / n) atTop (𝓝 (c*d)) := by
  refine (speed.mul (rate.comp mono.tendsto_atTop)).congr' ?_
  filter_upwards [mono.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n pn
  have eq : cost A 0 n = cost T 0 (t n) := congrArg height (h.link start mono.monotone n)
  simp only [Function.comp_apply,eq]
  field_simp

variable {I D Ω G J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype J] [Group G]
  {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
  {T : ∀ j, I → W j →L[ℝ] W j} {A : ∀ j, D → W j →L[ℝ] W j} {a : K → J → ℝ}
  {P : J → Set (ℝ × E)} {L : J → ℝ} {R : Ω → ℕ → E}
  {w : Ω → ℕ → I} {r : Ω → ℕ → D} {t : Ω → ℕ → ℕ} {M : Ω → ℕ → ℝ}
  {c : ℝ} {q : I → G}
  [MeasurableSpace I] {p : Measure I} [IsProbabilityMeasure p] [IsProbabilityMeasure μ]

/-- The hypothesis in the simultaneous theorem. Exponents are measured
in natural logarithms. A change of units does not affect criticality. -/
structure AtZero (p : Measure I) [IsProbabilityMeasure p] (T : ∀ j, I → W j →L[ℝ] W j)
    (a : K → J → ℝ) (L : J → ℝ) : Prop where
  positive : ∀ k j, 0 ≤ a k j
  growth : ∀ j, ∀ᵐ u ∂iid p, Tendsto (fun n : ℕ => logOp (T j) (readWord u n) / n)
    atTop (𝓝 (L j))
  active : ∃ k, weight a L k = 0
  critical : ∀ k, weight a L k ≤ 0

theorem AtZero.lift (h : AtZero p T a L) (law : MeasurePreserving w μ (iid p))
    (e : Excursion μ q w r T A t M c) (fam : ∀ j, Family μ R r (A j) (P j))
    (walk : ∀ᵐ x ∂μ, Strassen (R x)) :
    Critical a P (fun j => c*L j) := by
  have top (j : J) : (∃ z, (c*L j,z) ∈ P j) ∧ ∀ b ∈ P j, b.1 ≤ c*L j := by
    have grow := law.quasiMeasurePreserving.ae (h.growth j)
    obtain ⟨x,model,path,ret,start,inc,speed,lim⟩ := ((fam j).path.and
      (walk.and (e.letters.and (e.start.and (e.increasing.and (e.speed.and grow)))))).exists
    apply model.drift path ((ret j).drift start inc speed ?_)
    simp only [cost,prod_map,time_indices]
    exact lim
  have wgt (k) : weight a (fun j => c*L j) k = c * weight a L k := by
    simp only [weight,Finset.mul_sum,mul_left_comm (a k _) c]
  obtain ⟨k,hk⟩ := h.active
  refine ⟨h.positive, fun j => (top j).1,fun j => (top j).2,⟨k,?_⟩,fun i => ?_⟩
  · rw [wgt,hk,mul_zero]
  · rw [wgt]
    exact mul_nonpos_of_nonneg_of_nonpos e.pos.le (h.critical i)

end FlagRecovery.Barrier.Passage.Sharp
end
