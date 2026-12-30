import DistantWindow
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! ### RenewalCylinder -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {p : Measure ι} [IsProbabilityMeasure p] {E C : Set (ℕ → ι)}

def put (w : List ι) (ω : ℕ → ι) : ℕ → ι := w.foldr prepend ω

omit [Countable ι] [MeasurableSingletonClass ι] in
lemma put_meas (w : List ι) : Measurable (put w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact measurable_prepend.comp (measurable_const.prodMk ih)

def Reads (n : ℕ) (C : Set (ℕ → ι)) : Prop :=
  ∀ x y : ℕ → ι, (∀ j < n, x j = y j) → x ∈ C → y ∈ C

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma Reads.drop {n : ℕ} (h : Reads (n+1) C) (i : ι) :
    Reads n (prepend i ⁻¹' C) := by
  intro x y eq
  apply h (prepend i x) (prepend i y)
  rintro (_|k) hk
  · rfl
  · exact eq k (Nat.lt_of_succ_lt_succ hk)

lemma on_cylinders {a : ℝ} (n : ℕ) (hE : MeasurableSet E) (hC : MeasurableSet C)
    (r : Reads n C) (l : ∀ w : List ι, (iid p).real (put w ⁻¹' E) ≤ a) :
    (iid p).real (E ∩ C) ≤ a * (iid p).real C := by
  induction n generalizing E C with
  | zero =>
    by_cases hc : C = ∅
    · simp [hc]
    have e : C = univ := by
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hc
      exact eq_univ_of_forall fun y ↦ r x y (fun j h ↦ (Nat.not_lt_zero j h).elim) hx
    rw [e,inter_univ,probReal_univ,mul_one]
    exact l []
  | succ n ih =>
    apply hasSum_le _ (split_first p (hE.inter hC)) ((split_first p hC).mul_left a)
    intro i
    have m : Measurable (prepend i) := put_meas [i]
    have h := ih (m hE) (m hC) (r.drop i) (fun w ↦ l (i::w))
    rw [preimage_inter,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left h measureReal_nonneg

end Branch

end RenewalWindow
end

/-! ### RenewalDensity -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {p : Measure ι} [IsProbabilityMeasure p] {E C : Set (ℕ → ι)}

omit [Countable ι] [MeasurableSingletonClass ι] in
lemma short_approx (hE : MeasurableSet E) {δ : ℝ} (hd : 0 < δ)
    (p : Measure ι) [IsProbabilityMeasure p] :
    ∃ n : ℕ, ∃ D : Set (ℕ → ι), MeasurableSet D ∧ Reads n D ∧
      (iid p).real (symmDiff D E) < δ := by
  let U := measurableCylinders (fun _ : ℕ ↦ ι)
  have z : ∃ D : Set (Set (ℕ → ι)), D.Countable ∧ D ⊆ U ∧ (iid p) (⋃₀ D)ᶜ = 0 := by
    exact ⟨{univ},countable_singleton _,
      singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨D,d,l⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders z generateFrom_measurableCylinders.symm
    hE (ENNReal.ofReal_pos.mpr hd)
  have hm := MeasurableSet.of_mem_measurableCylinders d
  obtain ⟨s,T,_,e⟩ := (mem_measurableCylinders _).mp d
  refine ⟨s.sup id + 1,D,hm,?_,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp l⟩
  intro x y hxy
  have h : s.restrict x = s.restrict y := by
    funext i
    exact hxy i.val (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property))
  rw [e,mem_cylinder,mem_cylinder,h]
  exact id

/-- A fixed loss after every finite prefix forces zero probability.
The approximation step uses arbitrary cylinders of the product sigma
field, so no topology on the alphabet is needed. -/
theorem zero (hE : MeasurableSet E) {a : ℝ} (ha : a < 1)
    (l : ∀ w : List ι, (iid p).real (put w ⁻¹' E) ≤ a) :
    iid p E = 0 := by
  by_contra hn
  have ep : 0 < (iid p).real E := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn).symm
  have np : 0 ≤ a := measureReal_nonneg.trans (l [])
  obtain ⟨n,D,m,r,h⟩ := short_approx hE
    (show 0 < (1-a) * (iid p).real E / 2 from half_pos (mul_pos (sub_pos.mpr ha) ep)) p
  have g := on_cylinders n hE m r l
  rw [Set.symmDiff_def] at h
  have a₁ := (measureReal_mono (μ := iid p) (subset_union_left (s := D \ E) (t := E \ D))
    (measure_ne_top _ _)).trans_lt h
  have a₂ := (measureReal_mono (μ := iid p) (subset_union_right (s := D \ E) (t := E \ D))
    (measure_ne_top _ _)).trans_lt h
  have cd := measureReal_inter_add_diff (μ := iid p) (s := D) hE (measure_ne_top _ _)
  rw [inter_comm] at cd
  have de := measureReal_inter_add_diff (μ := iid p) (s := E) m (measure_ne_top _ _)
  have cmp : (iid p).real D ≤ (iid p).real E + (iid p).real (D \ E) := by
    have nz : 0 ≤ (iid p).real (E \ D) := measureReal_nonneg
    linarith
  have cost : a * (iid p).real (D \ E) ≤ (iid p).real (D \ E) :=
    mul_le_of_le_one_left measureReal_nonneg ha.le
  linarith [mul_le_mul_of_nonneg_left cmp np]

end Branch

end RenewalWindow
end

/-! ### RenewalWeight -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {p : Measure ι} [IsProbabilityMeasure p] {E C : Set (ℕ → ι)}

def weight (p : Measure ι) (w : List ι) : ℝ := (w.map (fun i ↦ p.real {i})).prod

omit [Countable ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure p] in
lemma weight_append (p : Measure ι) (w v : List ι) :
    weight p (w ++ v) = weight p w * weight p v := by
  simp [weight,List.prod_append]

omit [Countable ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure p] in
lemma weight_pos (hp : ∀ i, 0 < p.real {i}) (w : List ι) : 0 < weight p w := by
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact mul_pos (hp i) ih

lemma prefix_lower (p : Measure ι) [IsProbabilityMeasure p] (h : MeasurableSet E)
    (w : List ι) : weight p w * (iid p).real (put w ⁻¹' E) ≤ (iid p).real E := by
  induction w generalizing E with
  | nil => exact (one_mul _).le
  | cons i w ih =>
    have m : Measurable (prepend i) := put_meas [i]
    change p.real {i} * weight p w * (iid p).real (put w ⁻¹' (prepend i ⁻¹' E)) ≤ _
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (m h)) measureReal_nonneg).trans ?_
    have s := split_first p h
    rw [← s.tsum_eq]
    exact s.summable.le_tsum i (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma put_append (u v : List ι) (ω : ℕ → ι) :
    put (u ++ v) ω = put u (put v ω) := by
  exact List.foldr_append

lemma missed {δ : ℝ} (hd : 0 < δ) (h : MeasurableSet E) {v w : List ι}
    (hv : δ ≤ weight p v) (hw : δ ≤ weight p w)
    (hn : Disjoint (put v ⁻¹' E) (put w ⁻¹' E)) :
    (iid p).real E ≤ 1 - δ/2 := by
  have ff (u : List ι) (k : δ ≤ weight p u) :
      δ * (iid p).real (put u ⁻¹' E)ᶜ ≤ 1 - (iid p).real E := by
    rw [← probReal_univ (μ := iid p),← measureReal_compl h]
    exact (mul_le_mul_of_nonneg_right k measureReal_nonneg).trans (prefix_lower p h.compl u)
  have s : 1 ≤ (iid p).real (put v ⁻¹' E)ᶜ + (iid p).real (put w ⁻¹' E)ᶜ := by
    have e : (put v ⁻¹' E)ᶜ ∪ (put w ⁻¹' E)ᶜ = univ := by
      rw [← compl_inter,disjoint_iff_inter_eq_empty.mp hn,compl_empty]
    have l := measureReal_union_le (μ := iid p) (put v ⁻¹' E)ᶜ (put w ⁻¹' E)ᶜ
    rw [e,probReal_univ] at l
    exact l
  linarith [ff v hv,ff w hw,mul_le_mul_of_nonneg_left s hd.le]

end Branch

end RenewalWindow
end

/-! ### RenewalGraph -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {p : Measure ι} [IsProbabilityMeasure p] {E C : Set (ℕ → ι)}

/-- A pair can be moved to a useful position by any one of finitely
many intermediate words. All infinitely late coordinates of a record
are allowed, provided the displayed observations agree. -/
theorem no_graph {X Z : Type*} (Y : (ℕ → ι) → X) (record : (ℕ → ι) → Z)
    (hp : ∀ i, 0 < p.real {i}) (v w : List ι)
    (D : Finset (List ι))
    (hit : ∀ u : List ι, ∃ r ∈ D, ∀ ω,
      let x := put u (put (r ++ v) ω)
      let y := put u (put (r ++ w) ω)
      record x = record y ∧ Y x ≠ Y y)
    (g : Z → X) (meas : MeasurableSet {ω | Y ω = g (record ω)}) :
    iid p {ω | Y ω = g (record ω)} = 0 := by
  obtain ⟨r₀,h₀,_⟩ := hit []
  let f : List ι → ℝ := fun r ↦ min (weight p (r ++ v)) (weight p (r ++ w))
  obtain ⟨k,_,h⟩ := Finset.exists_min_image D f ⟨r₀,h₀⟩
  have hk : 0 < f k := lt_min (weight_pos hp _) (weight_pos hp _)
  refine zero meas (sub_lt_self 1 (half_pos hk)) (fun u ↦ ?_)
  obtain ⟨r,hr,hu⟩ := hit u
  have b := le_min_iff.mp (h r hr)
  apply missed hk (put_meas u meas) b.1 b.2
  apply Set.disjoint_left.mpr
  intro ω l m
  have a := hu ω
  exact a.2 (Eq.trans l (Eq.trans (congrArg g a.1) (Eq.symm m)))

end Branch

end RenewalWindow
end
