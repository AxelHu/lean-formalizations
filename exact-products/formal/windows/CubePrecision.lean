import CubeCoding
import Mathlib.MeasureTheory.Measure.Dirac

/-! ### RenewalPrice -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}

/-- Portion of the budget left for ordinary blocks. -/
def price (M δ : ℝ) (k : ℕ) := M / ((1 - δ/4) * (k+1:ℝ))

lemma remain {M δ : ℝ} (hm : 0 ≤ M) (hd : δ ≤ 1) {k j : ℕ}
    (hj : (j:ℝ) ≤ δ/4 * (k+1:ℝ)) :
    j ≤ k ∧ M / ((↑(k-j):ℝ)+1) ≤ price M δ k := by
  have h : 0 < 1 - δ/4 := by linarith
  have p : 0 < (1 - δ/4) * (k+1:ℝ) := by positivity
  have l : (j:ℝ) < (k:ℝ) + 1 := by linarith
  have n : j ≤ k := Nat.le_of_lt_succ (by exact_mod_cast l)
  refine ⟨n,?_⟩
  rw [Nat.cast_sub n]
  exact div_le_div_of_nonneg_left hm p (by linarith)

lemma balance {M δ T : ℝ} (hm : 0 ≤ M) (hd : δ ≤ 1) (ht : T ≤ (δ/4)*M)
    (k : ℕ) :
    (1-δ/2) * price M δ k + T/(k+1:ℝ) ≤ M/(k+1:ℝ) := by
  have h : 0 < 1 - δ/4 := by linarith
  have l : 1-δ/2 ≤ (1-δ/4)*(1-δ/4) := by nlinarith [sq_nonneg (δ/4)]
  have p : 0 ≤ price M δ k := by unfold price; positivity
  calc
    _ ≤ ((1-δ/4)*(1-δ/4)) * price M δ k + (δ/4)*M/(k+1:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right l p)
        (div_le_div_of_nonneg_right ht (by positivity))
    _ = _ := by
      unfold price
      field_simp
      ring

lemma ticks_pos {w : Word q ι} (h : 0 < w.length) : 0 < ticks w := by
  cases w with
  | nil => simp at h
  | cons a w => exact Nat.add_pos_left (Nat.succ_pos _) _

lemma ticks_eq (w : Word q ι) (x : Tape q ι) :
    level w.length (put w x) = ticks w := by
  simpa only [Nat.zero_add,level,Finset.range_zero,Finset.sum_empty,Nat.add_zero]
    using level_put w x 0

end Cube

end RenewalWindow
end

/-! ### RenewalHeavy -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

/-- J = jump + 1 has tail P(J ≥ j) = 1/j. It need not be independent
of the vector of digits. -/
def Heavy (p : Measure (Letter q ι)) :=
  ∀ n : ℕ, p.real {a | n ≤ a.jump} = 1 / ((n:ℝ)+1)

omit [Fintype ι] in
lemma jump_law (hp : Heavy p) (j n : ℕ) :
    (iid p).real {x | n ≤ (x j).jump} = 1 / ((n:ℝ)+1) := by
  rw [← hp n]
  have m : MeasurableSet {a : Letter q ι | n ≤ a.jump} := trivial
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p) j).measure_preimage m.nullMeasurableSet)

omit [Fintype ι] in
lemma jump_high (hp : Heavy p) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (iid p).real {x | t < ((x j).jump:ℝ)+1} ≤ 1/t := by
  have a : {x : Tape q ι | t < ((x j).jump:ℝ)+1} ⊆ {x | ⌊t⌋₊ ≤ (x j).jump} := by
    intro x hx
    have l : t < (((x j).jump+1:ℕ):ℝ) := by push_cast; exact hx
    exact Nat.le_of_lt_succ ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr l)
  refine (measureReal_mono a (measure_ne_top _ _)).trans ?_
  rw [jump_law hp]
  exact one_div_le_one_div_of_le ht (Nat.lt_floor_add_one _).le

omit [Fintype ι] in
lemma block_tail (hp : Heavy p) (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    (iid p).real {x | t < (level L x:ℝ)} ≤ (L:ℝ)^2 / t := by
  have l : 0 < (L:ℝ) := by exact_mod_cast hL
  let B : ℕ → Set (Tape q ι) := fun j ↦ {x | t/L < ((x j).jump:ℝ)+1}
  have a : {x : Tape q ι | t < (level L x:ℝ)} ⊆ ⋃ j ∈ Finset.range L, B j := by
    intro x hx
    by_contra hn
    have z (j : ℕ) (hj : j ∈ Finset.range L) : ((x j).jump:ℝ)+1 ≤ t/L :=
      le_of_not_gt (fun v ↦ hn (mem_iUnion₂.mpr ⟨j,hj,v⟩))
    have b := Finset.sum_le_card_nsmul (Finset.range L)
      (fun j ↦ ((x j).jump:ℝ)+1) (t/L) z
    rw [Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ l.ne'] at b
    apply not_le.mpr (show t < (level L x:ℝ) from hx)
    unfold level
    push_cast
    exact b
  refine (measureReal_mono a (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have b := Finset.sum_le_card_nsmul (Finset.range L)
    (fun j ↦ (iid p).real (B j)) (1/(t/L)) (fun j _ ↦ jump_high hp (div_pos ht l) j)
  rw [Finset.card_range,nsmul_eq_mul] at b
  refine b.trans_eq ?_
  field_simp

end Cube

end RenewalWindow
end

/-! ### RenewalLower -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

def firstGuess (d : ι → Fin q) : ι → ℝ := fun i ↦ (d i).val

lemma first_accuracy (hq : 1 < q) (x : Tape q ι) (h : k ≤ (x 0).jump) :
    dist (point x) (firstGuess (x 0).digit) ≤ factor q k := by
  let y := fun j ↦ x (j+1)
  have z : prepend (x 0) y = x := by
    funext j
    cases j <;> rfl
  have c : point x = letterMap (x 0) (point y) := by
    exact (congrArg point z.symm).trans (step hq (x 0) y)
  have qp : 0 < (q:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hq
  rw [c]
  apply (dist_pi_le_iff (factor_pos hq k).le).mpr
  intro i
  rw [Real.dist_eq,letterMap,firstGuess,add_sub_cancel_left,
    abs_of_nonneg (div_nonneg (in_cube hq y i).1 (by positivity))]
  calc
    _ ≤ (q:ℝ) / (q:ℝ)^((x 0).jump+1) :=
      div_le_div_of_nonneg_right (in_cube hq y i).2 (by positivity)
    _ = factor q (x 0).jump := by rw [factor,inv_pow,pow_succ]; field_simp
    _ ≤ factor q k := pow_le_pow_of_le_one (by positivity) (inverse_lt hq).le h

/-- Guess the most likely first digit on the event of a long jump.
No independence between digit and jump is assumed. -/
theorem heavy_lower (hq : 1 < q) (h : Heavy p) (k : ℕ) :
    ∃ d : ι → Fin q, 1 / (k+1:ℝ) / Fintype.card (ι → Fin q) ≤
      (iid p).real {x | dist (point x) (firstGuess d) ≤ factor q k} := by
  letI : Nonempty (ι → Fin q) := ⟨fun _ ↦ ⟨0,lt_trans zero_lt_one hq⟩⟩
  let B := fun d : ι → Fin q ↦ {x : Tape q ι | dist (point x) (firstGuess d) ≤ factor q k}
  have s : {x : Tape q ι | k ≤ (x 0).jump} ⊆ ⋃ d ∈ Finset.univ, B d := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨(x 0).digit,Finset.mem_univ _,first_accuracy hq x hx⟩
  have l := (measureReal_mono (μ := iid p) s (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Finset.univ B)
  rw [jump_law h] at l
  have n : (Fintype.card (ι → Fin q) : ℝ) ≠ 0 := by positivity
  have e : (∑ _d : ι → Fin q, 1 / (k+1:ℝ) / Fintype.card (ι → Fin q)) =
      1 / (k+1:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_div_cancel₀ _ n]
  obtain ⟨d,_,m⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (e.le.trans l)
  exact ⟨d,m⟩

end Cube

end RenewalWindow
end

/-! ### RenewalFine -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

/-- Small fibres at a deterministic resolution, measured in base q. -/
def Fine (A : (ι → ℝ) →ₗ[ℝ] F) (γ : ℝ) (k : ℕ) (E : Set (Tape q ι)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, A (point x) = A (point y) →
    dist (point x) (point y) ≤ 2 * γ * factor q k

lemma Fine.restrict (h : Fine A γ k E) (hq : 1 < q) (w : Word q ι)
    (l : ticks w ≤ k) : Fine A γ (k - ticks w) (put w ⁻¹' E) := by
  intro x hx y hy eq
  have o : A (point (put w x)) = A (point (put w y)) := by
    rw [point_put hq,point_put hq,map_add,map_add,map_smul,map_smul,eq]
  have b := h (put w x) hx (put w y) hy o
  rw [point_dist hq,show factor q k = factor q (ticks w) * factor q (k - ticks w) by
    rw [factor,factor,factor,← pow_add,Nat.add_sub_of_le l],mul_left_comm (2*γ)] at b
  exact le_of_mul_le_mul_left b (factor_pos hq _)

lemma Fine.pair (h : Fine A γ k E) {hq : 1 < q} {hγ : 0 < γ}
    {v w : Word q ι} (b : (experiment A hq L γ hγ).Pair () v w)
    (l : ticks v ≤ k) (same : ticks v = ticks w) :
    Disjoint (put v ⁻¹' E) (put w ⁻¹' E) ∧
    Fine A γ (k - ticks v) ((put v ⁻¹' E) ∪ (put w ⁻¹' E)) := by
  have diff (x y : Tape q ι) (hx : x ∈ put v ⁻¹' E) (hy : y ∈ put w ⁻¹' E)
      (eq : A (point x) = A (point y)) : False := by
    have e : A (point (put v x)) = A (point (put w y)) :=
      ((experiment A hq L γ hγ).step () v b.1 x y eq).trans (b.2.2.2.1 y)
    exact (b.2.2.2.2 x y).not_ge ((h _ hx _ hy e).trans
      (mul_le_of_le_one_right (by positivity) (factor_bound hq k)))
  refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ diff x x hx hy rfl,?_⟩
  intro x hx y hy eq
  rcases hx with xv|xw <;> rcases hy with yv|yw
  · exact h.restrict hq v l x xv y yv eq
  · exact (diff x y xv yw eq).elim
  · exact (diff y x yv xw eq.symm).elim
  · rw [same]
    exact h.restrict hq w (same ▸ l) x xw y yw eq

end Cube

end RenewalWindow
end

/-! ### RenewalShort -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

def short (q : ℕ) (ι : Type*) (L k : ℕ) (δ : ℝ) :=
  {x : Tape q ι | (level L x:ℝ) ≤ δ/4 * (k+1:ℝ)}

omit [Fintype ι] in
lemma short_bound {δ : ℝ} {w : Word q ι} (hw : w.length = L) (x : Tape q ι) :
    put w x ∈ short q ι L k δ ↔ (ticks w:ℝ) ≤ δ/4*(k+1:ℝ) := by
  change ((level L (put w x)):ℝ) ≤ _ ↔ _
  rw [← hw,ticks_eq]

omit [Fintype ι] in
lemma length_le {δ : ℝ} {w : Word q ι} (hw : w.length = L)
    (m : (put w ⁻¹' E).Nonempty) (h : E ⊆ short q ι L k δ) :
    (ticks w:ℝ) ≤ δ/4*(k+1:ℝ) := by
  obtain ⟨x,hx⟩ := m
  exact (short_bound hw x).mp (h hx)

theorem low_step {hq : 1 < q} {hγ : 0 < γ} (hL : 0 < L)
    (hp : ∀ i, 0 < p.real {i}) {δ M : ℝ} (hd : δ ≤ 1) (hm : 0 ≤ M)
    {v w : Word q ι} (pair : (experiment A hq L γ hγ).Pair () v w)
    (same : ticks v = ticks w) (hv : δ ≤ weight p v) (hw : δ ≤ weight p w)
    (me : MeasurableSet E) (fine : Fine A γ k E) (sub : E ⊆ short q ι L k δ)
    (ih : ∀ j < k, ∀ B : Set (Tape q ι), MeasurableSet B → Fine A γ j B →
      (iid p).real B ≤ M / (j+1:ℝ)) :
    (iid p).real E ≤ (1-δ/2) * price M δ k := by
  have c : 0 ≤ price M δ k := by
    have e : 0 < 1 - δ/4 := by linarith
    unfold price
    positivity
  have ub (u : Word q ι) (hu : u.length = L) :
      (iid p).real (put u ⁻¹' E) ≤ price M δ k := by
    by_cases h : (put u ⁻¹' E).Nonempty
    · obtain ⟨l,a⟩ := remain hm hd (length_le hu h sub)
      have pos := ticks_pos (w := u) (by rwa [hu])
      have le : k - ticks u < k := Nat.sub_lt (pos.trans_le l) pos
      exact (ih _ le _ (put_meas u me) (fine.restrict hq u l)).trans a
    · rw [not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      exact c
  have vlen : v.length = L := pair.1
  have wlen : w.length = L := pair.2.1
  by_cases half : (iid p).real (put v ⁻¹' E) ≤ price M δ k / 2
  · exact discount me hp v hv c half (fun u l ↦ ub u (l.trans vlen))
  have ev : (put v ⁻¹' E).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,measureReal_empty] at half
    linarith
  obtain ⟨l,a⟩ := remain hm hd (length_le vlen ev sub)
  have pos := ticks_pos (w := v) (by rwa [vlen])
  obtain ⟨d,narrow⟩ := fine.pair pair l same
  have both := (ih _ (Nat.sub_lt (pos.trans_le l) pos) _
    ((put_meas v me).union (put_meas w me)) narrow).trans a
  rw [measureReal_union d (put_meas w me)] at both
  exact discount me hp w hw c (by linarith) fun u e ↦ ub u (e.trans wlen)

end Cube

end RenewalWindow
end

/-! ### RenewalRisk -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

lemma heavy_step {hq : 1 < q} {hγ : 0 < γ} (hL : 0 < L)
    (hp : ∀ i, 0 < p.real {i}) (heavy : Heavy p) {δ M : ℝ}
    (hdp : 0 < δ) (hd : δ ≤ 1) (hm : 0 ≤ M)
    (ht : (L:ℝ)^2 / (δ/4) ≤ (δ/4)*M)
    {v w : Word q ι} (pair : (experiment A hq L γ hγ).Pair () v w)
    (same : ticks v = ticks w) (hv : δ ≤ weight p v) (hw : δ ≤ weight p w)
    (me : MeasurableSet E) (fine : Fine A γ k E) :
    (iid p).real E ≤ M / (k+1:ℝ) := by
  induction k using Nat.strong_induction_on generalizing E with
  | h k ih =>
    let D := short q ι L k δ
    have md : MeasurableSet D :=
      measurableSet_le ((measurable_of_countable (fun t : ℕ ↦ (t:ℝ))).comp (level_meas L)) measurable_const
    have narrow : Fine A γ k (E ∩ D) :=
      fun x hx y hy ↦ fine x hx.1 y hy.1
    have b := low_step hL hp hd hm pair same hv hw (me.inter md) narrow inter_subset_right
      (fun j hj _ m u ↦ ih j hj m u)
    have t : (iid p).real (E \ D) ≤ (L:ℝ)^2 / (δ/4) / (k+1:ℝ) := by
      rw [show (L:ℝ)^2 / (δ/4) / (k+1:ℝ) = (L:ℝ)^2 / (δ/4 * (k+1:ℝ)) by field_simp]
      have est := block_tail heavy hL (show 0 < δ/4 * (k+1:ℝ) by positivity)
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans est
      intro x he
      change δ / 4 * (k+1:ℝ) < (level L x : ℝ)
      exact lt_of_not_ge he.2
    rw [← measureReal_inter_add_diff md (measure_ne_top _ _)]
    exact (add_le_add b t).trans (balance hm hd ht k)

/-- Uniform in the estimator and in the requested resolution. -/
theorem heavy_at_factor (hq : 1 < q) (hl : lattice A.ker)
    (hp : ∀ i, 0 < p.real {i}) (heavy : Heavy p) :
    ∃ γ > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ g : F → (ι → ℝ), Measurable (g ∘ A) →
      (iid p).real {x | dist (point x) (g (A (point x))) ≤ γ * factor q k} ≤
        M / (k+1:ℝ) := by
  obtain ⟨L,hL,γ,hγ,v,w,same,pair⟩ := padded_pair A hq ((hidden_iff hq _).mpr hl)
  let δ := min (1:ℝ) (min (weight p v) (weight p w))
  have d1 : δ ≤ 1 := min_le_left _ _
  have d : 0 < δ := lt_min one_pos (lt_min (weight_pos hp v) (weight_pos hp w))
  let M := max (1:ℝ) (((L:ℝ)^2 / (δ/4)) / (δ/4))
  have m : 1 ≤ M := le_max_left _ _
  have t : (L:ℝ)^2 / (δ/4) ≤ (δ/4)*M := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨γ,hγ,M,m,?_⟩
  intro k g mg
  have u := point_meas (ι := ι) hq
  refine heavy_step hL hp heavy d d1 (one_pos.le.trans m) t pair same
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (measurableSet_le (u.dist (mg.comp u)) measurable_const) ?_
  intro x hx y hy eq
  change dist (point x) (g (A (point x))) ≤ _ at hx
  change dist (point y) (g (A (point y))) ≤ _ at hy
  rw [eq] at hx
  exact ((dist_triangle_right _ _ _).trans (add_le_add hx hy)).trans_eq (by ring)

end Cube

end RenewalWindow
end

/-! ### RenewalFixed -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (ι → ℝ) →ₗ[ℝ] F} {γ : ℝ} {E : Set (Tape q ι)}
    {k L : ℕ} {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

omit [Fintype ι] in
lemma remove_shift (hq : 1 < q) {d : ℕ} (hd : factor q d ≤ γ)
    {M : ℝ} (hm : 1 ≤ M) (a : Tape q ι → ℝ)
    (h : ∀ j : ℕ, (iid p).real {x | a x ≤ γ * factor q j} ≤ M/(j+1:ℝ)) (k : ℕ) :
    (iid p).real {x | a x ≤ factor q k} ≤ (M * (d+1:ℝ)) / (k+1:ℝ) := by
  by_cases e : d ≤ k
  · have l : factor q k ≤ γ * factor q (k-d) := by
      have b := mul_le_mul_of_nonneg_right hd (factor_pos hq (k-d)).le
      rwa [factor,factor,← pow_add,Nat.add_sub_of_le e] at b
    have lt : (iid p).real {x | a x ≤ factor q k} ≤ M / ((↑(k-d):ℝ)+1) :=
      (measureReal_mono (fun x hx ↦ le_trans hx l) (measure_ne_top _ _)).trans (h (k-d))
    refine lt.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (one_pos.le.trans hm)
    rw [Nat.cast_sub e]
    have nn : (d:ℝ) ≤ k := by exact_mod_cast e
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr nn)]
  · apply le_trans measureReal_le_one
    rw [le_div_iff₀ (by positivity),one_mul]
    have a : (k:ℝ) ≤ d := by exact_mod_cast (not_le.mp e).le
    exact (show (k:ℝ)+1 ≤ (d:ℝ)+1 by linarith).trans (le_mul_of_one_le_left (by positivity) hm)

/-- At every precision q^(-k) the best success probability is bounded
above and below by positive multiples of 1/(k+1). -/
theorem two_sided (hq : 1 < q) (hl : lattice A.ker)
    (hp : ∀ i, 0 < p.real {i}) (heavy : Heavy p) :
    ∃ C ≥ (1:ℝ), ∀ k : ℕ,
      (∀ g : F → (ι → ℝ), Measurable (g ∘ A) →
        (iid p).real {x | dist (point x) (g (A (point x))) ≤ factor q k} ≤ C/(k+1:ℝ)) ∧
      (∃ d : ι → Fin q, 1/(k+1:ℝ) / Fintype.card (ι → Fin q) ≤
        (iid p).real {x | dist (point x) (firstGuess d) ≤ factor q k}) := by
  obtain ⟨γ,hγ,M,hm,h⟩ := heavy_at_factor hq hl hp heavy
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hγ (inverse_lt hq)
  have fact : factor q d ≤ γ := hd.le
  refine ⟨M * (d+1:ℝ),one_le_mul_of_one_le_of_one_le hm (by simp),fun k ↦
    ⟨fun g mg ↦ ?_,heavy_lower hq heavy k⟩⟩
  exact remove_shift hq fact hm (fun x ↦ dist (point x) (g (A (point x))))
    (fun j ↦ h j g mg) k

end Cube

end RenewalWindow
end

/-! ### RenewalSquare -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}

lemma slope_meas (t : ℝ) : Measurable (slope t) :=
  (measurable_pi_apply false).add (measurable_const.mul (measurable_pi_apply true))

/-- The rational-slope half of the square example. Distances here
are coordinate maxima. The upper bound holds for all Borel guesses. -/
theorem square {p : Measure (Letter 2 Bool)} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (heavy : Heavy p) (r : ℚ) :
    (∀ g : ℝ → Bool → ℝ, Measurable g →
      iid p {x | point x = g (point x false + (r:ℝ)*point x true)} = 0) ∧
    ∃ C ≥ (1:ℝ), ∀ k : ℕ,
      (∀ g : ℝ → Bool → ℝ, Measurable g →
        (iid p).real {x | dist (point x) (g (point x false + (r:ℝ)*point x true))
          ≤ ((2:ℝ)⁻¹)^k} ≤ C/(k+1:ℝ)) ∧
      ∃ d : Bool → Fin 2, 1/(k+1:ℝ)/4 ≤
        (iid p).real {x | dist (point x) (firstGuess d) ≤ ((2:ℝ)⁻¹)^k} := by
  have b : 1 < (2:ℕ) := by decide
  have h := (hidden_iff b _).mp ((rational b (r:ℝ)).mpr ⟨r,rfl⟩)
  obtain ⟨C,c,t⟩ := two_sided b h hp heavy
  refine ⟨fun g m ↦ ?_,C,c,fun k ↦ ⟨fun g m ↦ ?_,?_⟩⟩
  · exact graph_null (slope (r:ℝ)) b h hp g (m.comp (slope_meas _))
  · simpa only [slope_eq,factor,Nat.cast_ofNat] using (t k).1 g (m.comp (slope_meas _))
  · have l := (t k).2
    have d : Fintype.card (Bool → Fin 2) = 4 := by simp
    simpa only [d,factor,Nat.cast_ofNat] using l

end Cube

end RenewalWindow
end

/-! ### RenewalDistribution -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Cube.SquareLaw

abbrev Symbol := Letter 2 Bool

def tail (j : ℕ) : ℝ := 1/((j:ℝ)+1)
def charge (j : ℕ) : ℝ := tail j - tail (j+1)

lemma charge_pos (j : ℕ) : 0 < charge j := by
  unfold charge tail
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith))

lemma total : HasSum charge 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (charge_pos j).le) _).mpr
  have h : Tendsto tail atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [charge,Finset.sum_range_sub',show tail 0 = 1 by simp [tail],sub_zero]
    using (show Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (tail j - tail (j+1)))
      atTop (𝓝 (tail 0 - 0)) by
        simp only [Finset.sum_range_sub']
        exact tendsto_const_nhds.sub h)

lemma charges (k : ℕ) : HasSum (fun j ↦ if k ≤ j then charge j else 0) (tail k) := by
  have h := (hasSum_nat_add_iff' (f := charge) k).mpr total
  rw [show ∑ i ∈ Finset.range k, charge i = 1 - tail k by
    simp only [charge,Finset.sum_range_sub',show tail 0 = 1 by simp [tail]],sub_sub_cancel] at h
  apply (hasSum_nat_add_iff' k).mp
  have z : (∑ j ∈ Finset.range k, if k ≤ j then charge j else 0) = 0 :=
    Finset.sum_eq_zero fun j e ↦ if_neg (not_le.mpr (Finset.mem_range.mp e))
  rw [z,sub_zero]
  simpa only [Nat.le_add_left, if_true] using h

def cell (j : ℕ) (d : Bool → Fin 2) : Measure Symbol :=
  ENNReal.ofReal (charge j / 4) • Measure.dirac ⟨j,d⟩

def row (j : ℕ) : Measure Symbol := Measure.sum (cell j)

def law : Measure Symbol := Measure.sum row

lemma row_tail (j k : ℕ) :
    row j {a | k ≤ a.jump} = ENNReal.ofReal (if k ≤ j then charge j else 0) := by
  have sz : Fintype.card (Bool → Fin 2) = 4 := by simp
  have h (d : Bool → Fin 2) : cell j d {a | k ≤ a.jump} =
      if k ≤ j then ENNReal.ofReal (charge j / 4) else 0 := by
    rw [cell,Measure.smul_apply,Measure.dirac_apply]
    by_cases b : k ≤ j <;> simp [b,Set.indicator]
  rw [row,Measure.sum_apply_of_countable,tsum_fintype]
  simp only [h,Finset.sum_const,Finset.card_univ,sz,nsmul_eq_mul]
  by_cases b : k ≤ j
  · rw [if_pos b,if_pos b]
    norm_num
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · simp [b]

lemma law_tail (k : ℕ) :
    law {a | k ≤ a.jump} = ENNReal.ofReal (tail k) := by
  rw [law,Measure.sum_apply_of_countable]
  simp only [row_tail]
  rw [← (charges k).tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ (charges k).summable]
  intro j
  split
  · exact (charge_pos j).le
  · exact le_rfl

end Cube.SquareLaw

end RenewalWindow
end

/-! ### RenewalConcrete -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Cube.SquareLaw

instance : IsProbabilityMeasure law where
  measure_univ := by
    simpa [tail] using law_tail 0

lemma heavy : Heavy law := by
  intro k
  rw [measureReal_def,law_tail,ENNReal.toReal_ofReal (by unfold tail; positivity)]
  rfl

/-- The precise probability of every letter of the square system. -/
theorem letter (j : ℕ) (d : Bool → Fin 2) :
    law.real {⟨j,d⟩} = 1 / (4 * (j+1:ℝ) * (j+2:ℝ)) := by
  have eq : law {⟨j,d⟩} = ENNReal.ofReal (charge j / 4) := by
    rw [law,Measure.sum_apply_of_countable,tsum_eq_single j]
    · rw [row,Measure.sum_apply_of_countable,tsum_eq_single d]
      · simp [cell,Measure.smul_apply]
      · intro e ne
        simp [cell,Measure.smul_apply,Set.indicator,ne]
    · intro i ni
      rw [row,Measure.sum_apply_of_countable]
      simp [cell,Measure.smul_apply,Set.indicator,ni]
  have hp := charge_pos j
  rw [measureReal_def,eq,ENNReal.toReal_ofReal (by positivity),charge,tail,tail]
  push_cast
  field_simp
  ring

lemma positive (a : Symbol) : 0 < law.real {a} := by
  cases a
  rw [letter]
  positivity

/-- No assumption on the letter law remains in this specialization. -/
theorem concrete (r : ℚ) :
    (∀ g : ℝ → Bool → ℝ, Measurable g →
      iid law {x | point x = g (point x false + (r:ℝ)*point x true)} = 0) ∧
    ∃ C ≥ (1:ℝ), ∀ k : ℕ,
      (∀ g : ℝ → Bool → ℝ, Measurable g →
        (iid law).real {x | dist (point x) (g (point x false + (r:ℝ)*point x true))
          ≤ ((2:ℝ)⁻¹)^k} ≤ C/(k+1:ℝ)) ∧
      ∃ d : Bool → Fin 2, 1/(k+1:ℝ)/4 ≤
        (iid law).real {x | dist (point x) (firstGuess d) ≤ ((2:ℝ)⁻¹)^k} :=
  square positive heavy r

end Cube.SquareLaw

end RenewalWindow
end
