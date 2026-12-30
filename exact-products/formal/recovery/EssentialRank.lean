import RelativeChannels
import WalkInformation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! ### IncrementRank -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail FlagRecovery.Barrier.Address

variable {A G Z : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MeasurableMul₂ G] [MulAction G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}


/-- Rank is measured on the map itself. With the prefix known, no
measurability of a choice of left inverse as a function of maps is used. -/
structure Rank (G Z : Type*) [Monoid G] [MulAction G Z] [MeasurableSpace G]
    [MeasurableSpace Z] where
  size : G → ℕ
  measurable : Measurable size
  outer : ∀ u b, size (u*b) ≤ size u
  inner : ∀ u b, size (u*b) ≤ size b
  restore : ∀ u b, size (u*b) = size b →
    ∃ f : Z → Z, Measurable f ∧ ∀ z : Z, f ((u*b) • z) = b • z

variable (K : Rank G Z)

def waiting (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (k n : ℕ) :=
  iid p {w | k < K.size (productAt L n w)}

lemma test_size (hL : Measurable L) (k n : ℕ) :
    MeasurableSet {w | k < K.size (productAt L n w)} :=
  measurableSet_lt measurable_const
    (K.measurable.comp ((measurable_position hL n).comp (measurable_takeWord n)))

omit [MeasurableMul₂ G] in
lemma wait_le (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (k n : ℕ) :
    waiting K p L k n ≤ 1 := prob_le_one

/-- The minimum is essential across all word lengths.
A null collection of maps of lower rank does not determine it. -/
theorem essential (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L) :
    ∃ k m, 0 < m ∧ waiting K p L k m < 1 ∧
      ∀ n, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L n w) := by
  classical
  let P := fun k ↦ ∃ n, 0 < n ∧ waiting K p L k n < 1
  have hex : ∃ k, P k := by
    refine ⟨K.size 1,1, Nat.zero_lt_succ _,?_⟩
    have h : {w | K.size 1 < K.size (productAt L 1 w)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have h := K.outer 1 (productAt L 1 w)
      rw [one_mul] at h
      exact h.not_gt hw
    simp [waiting,h]
  let k := Nat.find hex
  obtain ⟨m,hm,ht⟩ := Nat.find_spec hex
  refine ⟨k,m,hm,ht,?_⟩
  intro n
  by_cases hz : k = 0
  · simp [hz]
  have pos := Nat.pos_of_ne_zero hz
  have hs : ∀ j, 0 < j → ∀ᵐ w ∂iid p, k - 1 < K.size (productAt L j w) := by
    intro j hj
    apply (mem_ae_iff_prob_eq_one (test_size K hL (k-1) j)).mpr
    exact le_antisymm (wait_le K p L (k-1) j)
      (not_lt.mp (fun h ↦ Nat.find_min hex (show k-1 < k by omega) ⟨j,hj,h⟩))
  rcases n with _|n
  · filter_upwards [hs 1 (by decide)] with w hw
    have h := K.outer 1 (productAt L 1 w)
    rw [one_mul] at h
    simp only [productAt,position,List.ofFn_zero,List.prod_nil]
    omega
  · filter_upwards [hs (n+1) (by omega)] with w hw
    omega

end FlagRecovery.Increments
end

/-! ### IncrementLinear -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def dimension (B : E →L[ℝ] E) :=
  finrank ℝ (LinearMap.range B.toLinearMap)

omit [FiniteDimensional ℝ E] in
lemma kernel_order (A B : E →L[ℝ] E) :
    LinearMap.ker B.toLinearMap ≤ LinearMap.ker (A.comp B).toLinearMap :=
  LinearMap.ker_le_ker_comp B.toLinearMap A.toLinearMap

lemma outer_rank (A B : E →L[ℝ] E) : dimension (A.comp B) ≤ dimension A := by
  unfold dimension
  apply Submodule.finrank_mono
  exact LinearMap.range_comp_le_range _ _

lemma inner_rank (A B : E →L[ℝ] E) : dimension (A.comp B) ≤ dimension B := by
  have h := Submodule.finrank_mono (kernel_order A B)
  have h1 := B.toLinearMap.finrank_range_add_finrank_ker
  have h2 := (A.comp B).toLinearMap.finrank_range_add_finrank_ker
  unfold dimension
  omega

/-- The affine readout used later will also account for translations. -/
lemma undo (A B : E →L[ℝ] E) (h : dimension (A.comp B) = dimension B) :
    ∃ f : E →L[ℝ] E, ∀ x, f (A (B x)) = B x := by
  have h1 := B.toLinearMap.finrank_range_add_finrank_ker
  have h2 := (A.comp B).toLinearMap.finrank_range_add_finrank_ker
  unfold dimension at h
  have eq : LinearMap.ker B.toLinearMap = LinearMap.ker (A.comp B).toLinearMap :=
    Submodule.eq_of_le_of_finrank_le (kernel_order A B) (by omega)
  let U := LinearMap.range B.toLinearMap
  let F := A.toLinearMap.comp U.subtype
  have inj : LinearMap.ker F = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨w,hw⟩ := x.property
    have h0 : A (B w) = 0 := by
      change A.toLinearMap (B.toLinearMap w) = 0
      rw [hw]
      exact hx
    have hm : w ∈ LinearMap.ker B.toLinearMap := by rw [eq]; exact h0
    rw [Submodule.mem_bot]
    exact Subtype.ext (hw.symm.trans (show B.toLinearMap w = 0 from hm))
  obtain ⟨f,hf⟩ := F.exists_leftInverse_of_injective inj
  refine ⟨(U.subtype.comp f).toContinuousLinearMap,?_⟩
  intro x
  let z : U := ⟨B x,x,rfl⟩
  have e := LinearMap.congr_fun hf z
  exact congrArg U.subtype e

end FlagRecovery.Increments
end

/-! ### IncrementDimension -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [Monoid G] [MulAction G E]
    {A : G → E →L[ℝ] E}


omit [MeasurableSpace E] [BorelSpace E] [Monoid G] [MulAction G E] in
lemma dimension_map (hA : ∀ U, IsOpen U → MeasurableSet (A ⁻¹' U)) :
    Measurable (fun u ↦ dimension (A u)) := by
  have h (n : ℕ) : MeasurableSet {u | n ≤ dimension (A u)} := by
    have e : {u | n ≤ dimension (A u)} =
        A ⁻¹' {f : E →L[ℝ] E | ↑n ≤ (f : E →ₗ[ℝ] E).rank} := by
      ext u
      change (n ≤ dimension (A u)) ↔ ↑n ≤ Module.rank ℝ (LinearMap.range (A u).toLinearMap)
      rw [← Module.finrank_eq_rank]
      exact (Nat.cast_le (α := Cardinal)).symm
    rw [e]
    exact hA _ (isOpen_setOf_nat_le_rank n)
  apply measurable_to_countable'
  intro n
  have he : (fun u ↦ dimension (A u)) ⁻¹' {n} =
      {u | n ≤ dimension (A u)} \ {u | n+1 ≤ dimension (A u)} := by
    ext u
    change dimension (A u) = n ↔ n ≤ dimension (A u) ∧ ¬n+1 ≤ dimension (A u)
    omega
  rw [he]
  exact (h n).diff (h (n+1))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace G] in
lemma affine_linear (h : ∀ (u : G) (x : E), u • x = A u x + u • (0:E)) (u b : G) :
    A (u*b) = (A u).comp (A b) := by
  ext x
  have e : A (u*b) x + (u*b) • (0:E) = u • (b • x) := by rw [← h,mul_smul]
  rw [mul_smul, h u (b • x), h b x,h u (b • (0:E)),map_add,add_assoc] at e
  exact add_right_cancel e

/-- Every finite-dimensional real affine action with measurable linear
part has this rank, allowing zero and singular linear parts. -/
def affineRank (hA : ∀ U, IsOpen U → MeasurableSet (A ⁻¹' U))
    (h : ∀ (u : G) (x : E), u • x = A u x + u • (0:E)) :
    Rank G E where
  size := fun u ↦ dimension (A u)
  measurable := dimension_map hA
  outer := fun u b ↦ by rw [affine_linear h]; exact outer_rank _ _
  inner := fun u b ↦ by rw [affine_linear h]; exact inner_rank _ _
  restore := by
    intro u b he
    rw [affine_linear h] at he
    obtain ⟨f,hf⟩ := undo (A u) (A b) he
    let r := fun x : E ↦ f (x - (u*b) • (0:E)) + b • (0:E)
    have hr : Continuous r := (f.continuous.comp (continuous_id.sub continuous_const)).add
      continuous_const
    refine ⟨r,hr.measurable,?_⟩
    intro z
    unfold r
    rw [h (u*b) z,add_sub_cancel_right,affine_linear h,ContinuousLinearMap.comp_apply,
      hf,h b z]

end FlagRecovery.Increments
end

/-! ### IncrementWaiting -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail FlagRecovery.Barrier.Address

variable {A G Z : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MeasurableMul₂ G] [MulAction G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}


variable (K : Rank G Z)

lemma wait_add (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (k n m : ℕ) :
    waiting K p L k (n + m) ≤ waiting K p L k m * waiting K p L k n := by
  let S : Set (Fin m → A) := {t | k < K.size (position L t)}
  let U := {w | k < K.size (productAt L n w)}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (K.measurable.comp (measurable_position hL m))
  have hU : MeasurableSet U := test_size K hL k n
  have h := congrArg (fun μ : Measure ((Fin m → A) × (ℕ → A)) ↦ μ (S ×ˢ U)) (cut p m)
  dsimp only at h
  rw [Measure.map_apply ((measurable_takeWord m).prodMk (measurable_tailSeq m)) (hS.prod hU),
    Measure.prod_prod, Measure.map_apply (measurable_takeWord m) hS] at h
  refine le_trans (measure_mono ?_) h.le
  intro w hw
  change k < K.size (productAt L (n+m) w) at hw
  rw [products_split] at hw
  exact ⟨lt_of_lt_of_le hw (K.outer _ _),lt_of_lt_of_le hw (K.inner _ _)⟩

lemma wait_multiple (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (k m j : ℕ) :
    waiting K p L k (m*j) ≤ (waiting K p L k m)^j := by
  induction j with
  | zero => rw [pow_zero]; exact wait_le _ _ _ _ _
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ']
    exact (wait_add K p hL k (m*j) m).trans (mul_le_mul_right ih _)

lemma wait_geometric (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (k m n : ℕ) :
    waiting K p L k n ≤ (waiting K p L k m)^(n/m) := by
  have h := wait_add K p hL k (n%m) (m*(n/m))
  rw [Nat.mod_add_div] at h
  refine h.trans ?_
  simpa using mul_le_mul' (wait_multiple K p hL k m (n/m)) (wait_le K p L k (n%m))

end FlagRecovery.Increments
end
