import SharpCylinders

/-!
## Repetition inside a finite quotient

The proof of positivity only needs nonnegative weights. A strict word
produces positive-probability cylinders at arbitrarily negative levels,
and the zero-radius obstruction excludes them.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G J K : Type*} [Fintype J] [Fintype K] [Nonempty K]
    {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, Nontrivial (V j)] {T : ∀ j, I → V j →L[ℝ] V j} {a : K → J → ℝ}

theorem sub_joint (inj : ∀ j i, Function.Injective (T j i)) (pos : ∀ k j, 0 ≤ a k j)
    (u v : List I) :
    jointCost T a (u++v) ≤ jointCost T a u + jointCost T a v := by
  refine sup'_le _ _ (fun k hk => ?_)
  have h (j) : logOp (T j) (u++v) ≤ logOp (T j) u + logOp (T j) v := by
    simpa [bill, logOp] using bill_sub (inj j) 0 u v
  have cmp := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (h j) (pos k j))
  simp only [mul_add,sum_add_distrib] at cmp
  exact cmp.trans (add_le_add
    (le_sup' (fun i => ∑ j, a i j * logOp (T j) u) hk)
    (le_sup' (fun i => ∑ j, a i j * logOp (T j) v) hk))

theorem joint_zero (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ) :
    jointCost T a [] = 0 := by
  simp [jointCost, logOp, height, prodOp]

variable [TopologicalSpace I] [MeasurableSpace I] {p : Measure I}

/-- Strict tests use the support, including non-atomic letters. -/
def Strict (p : Measure I) (H : List I → ℝ) :=
  ∃ w, w ≠ [] ∧ (∀ i ∈ w, i ∈ p.support) ∧ H w < 0

variable [Group G] [Finite G]

theorem deep_loop (q : I → G) {H : List I → ℝ}
    (empty : H [] = 0) (sub : ∀ u v, H (u++v) ≤ H u + H v)
    (strict : Strict p H) (C : ℝ) :
    ∃ u, u ≠ [] ∧ (∀ i ∈ u, i ∈ p.support) ∧ state q u = 1 ∧ H u < -C := by
  obtain ⟨w,ne,supp,neg⟩ := strict
  have repeat_cost (n : ℕ) : H (List.replicate n w).flatten ≤ n * H w := by
    induction n with
    | zero => simp [empty]
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,Nat.cast_succ]
      exact (sub _ _).trans (by linarith)
  have dec := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg neg
  obtain ⟨m,hm,lt⟩ := ((eventually_gt_atTop 0).and (dec.eventually_lt_atBot (-C))).exists
  let r := orderOf (state q w)
  have pr : 0 < r := orderOf_pos _
  let n := r * m
  have mn : m ≤ n := Nat.le_mul_of_pos_left _ pr
  have pn := hm.trans_le mn
  refine ⟨(List.replicate n w).flatten, ?_, ?_, ?_, ?_⟩
  · intro e
    have bad := repeat_cost n
    rw [e,empty] at bad
    exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr pn) neg).not_ge bad
  · intro i hi
    obtain ⟨u,hu,hui⟩ := List.mem_flatten.mp hi
    exact supp _ ((List.mem_replicate.mp hu).2 ▸ hui)
  · rw [state_copies,show n = orderOf (state q w) * m from rfl,
      pow_mul,pow_orderOf_eq_one,one_pow]
  · exact (repeat_cost n).trans_lt ((mul_le_mul_of_nonpos_right
      (Nat.cast_le.mpr mn) neg.le).trans_lt lt)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℕ → I}
  [IsProbabilityMeasure p] [SecondCountableTopology I] [BorelSpace I]

omit [BorelSpace I] in
theorem typical_support (law : MeasurePreserving w μ (iid p)) :
    ∀ᵐ x ∂μ, ∀ n, ∀ i ∈ readWord (w x) n, i ∈ p.support := by
  have letter : ∀ᵐ x ∂μ, ∀ i : ℕ, w x i ∈ p.support := by
    apply ae_all_iff.mpr
    intro i
    have ev := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).comp law
    exact ev.quasiMeasurePreserving.ae Measure.support_mem_ae
  filter_upwards [letter] with x hx
  intro n i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact hx j.val

omit [BorelSpace I] in
theorem strict_of_lower [IsProbabilityMeasure μ] (law : MeasurePreserving w μ (iid p))
    {H : List I → ℝ} (zero : H [] = 0) {b : ℝ} (hb : b < 0)
    (lo : ∀ᵐ x ∂μ, Lower (normalized (fun n => H (readWord (w x) n))) b) :
    Strict p H := by
  obtain ⟨x,hx,ok⟩ := (lo.and (typical_support law)).exists
  obtain ⟨n,hn,pos⟩ := ((hx.near _ (by linarith : b < b/2)).and_eventually scale_pos).exists
  have neg : H (readWord (w x) n) < 0 :=
    ((div_le_iff₀ pos).mp hn).trans_lt (mul_neg_of_neg_of_pos (by linarith : b/2 < 0) pos)
  exact ⟨_, fun e => neg.ne ((congrArg H e).trans zero), ok n, neg⟩

variable [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] {q : I → G}

theorem deep_prefix (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (hp : ∀ j, Continuous (T j)) (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) (strict : Strict p (jointCost T a)) (C : ℝ) :
    ∃ᶠ x in ae μ, ∃ n, state q (readWord (w x) n) = 1 ∧
      jointCost T a (readWord (w x) n) < -C := by
  obtain ⟨u,ne,supp,loop,low⟩ := deep_loop q (joint_zero T a)
    (sub_joint inj pos) strict C
  let B : (ℕ → I) → Prop := fun f => state q (readWord f u.length) = 1 ∧
    jointCost T a (readWord f u.length) < -C
  have op : IsOpen {f | B f} :=
    ((isOpen_discrete ({1} : Set G)).preimage
      (continuous_state hq u.length)).inter (isOpen_lt (continuous_cost hp inj a u.length)
        continuous_const)
  have hit (f : ℕ → I) (eq : readWord f u.length = u) : B f := by
    unfold B
    rw [eq]
    exact ⟨loop,low⟩
  exact (cylinder law ne supp op hit).mono fun _ g => ⟨u.length,g⟩

/-- A return schedule must enumerate every loop, not just a selection of loops. -/
def CompleteReturns (q : I → G) (u : ℕ → I) (t : ℕ → ℕ) :=
  ∀ n, state q (readWord u n) = 1 → ∃ m, t m = n

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : J → Set (ℝ × E)} {L : J → ℝ} {S : Ω → ℕ → E}
    {r : Ω → ℕ → D} {A : ∀ j, D → V j →L[ℝ] V j} {t : Ω → ℕ → ℕ}

theorem positive_of_strict [IsProbabilityMeasure μ]
    (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (hp : ∀ j, Continuous (T j)) (inj : ∀ j i, Function.Injective (T j i))
    (tie : Critical a B L) (fam : ∀ j, Family μ S r (A j) (B j))
    (returns : ∀ᵐ x ∂μ, CompleteReturns q (w x) (t x))
    (link : ∀ᵐ x ∂μ, ∀ m, jointCost T a (readWord (w x) (t x m)) = sample a A r x m)
    (strict : Strict p (jointCost T a)) :
    0 < radius (vectors a B L) := by
  apply positive_of_cylinders tie fam
  intro C
  refine ((deep_prefix law hq hp inj tie.positive strict C).and_eventually
    (returns.and link)).mono ?_
  rintro x ⟨⟨n,loop,low⟩,enum,eq⟩
  obtain ⟨m,rfl⟩ := enum n loop
  exact ⟨m, by rwa [← eq]⟩

end FlagRecovery.Barrier.Passage.Sharp
end
