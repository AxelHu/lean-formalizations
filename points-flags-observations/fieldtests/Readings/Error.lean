import Readings.Prices

/-! # Computable perturbations and sharpness -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Surplus

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

variable [Fintype V]

def surplus (p : V → ℝ) := ∑ i, max (p i) 0

/-- Exact worst error of one budget over all subsets. -/
def costError (p q : V → ℝ) (x y : ℝ) :=
  max (surplus (q-p) - (y-x)) (y-x + surplus (p-q))

theorem high (p : V → ℝ) (S : Finset V) : (∑ i ∈ S, p i) ≤ surplus p := by
  apply le_trans (sum_le_sum (fun i (_ : i ∈ S) ↦ le_max_left (p i) 0))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ ↦ le_max_right _ _)

theorem attained (p : V → ℝ) : ∃ S : Finset V, (∑ i ∈ S, p i) = surplus p := by
  refine ⟨univ.filter fun i ↦ 0 ≤ p i,?_⟩
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · exact (max_eq_left ‹0 ≤ p i›).symm
  · exact (max_eq_right (le_of_not_ge ‹¬0 ≤ p i›)).symm

theorem costError_iff {p q : V → ℝ} {x y : ℝ} :
    costError p q x y ≤ ε ↔ ∀ S : Finset V,
      |leftover q y S - leftover p x S| ≤ ε := by
  have he (p q : V → ℝ) (S : Finset V) :
      (∑ i ∈ S, (p-q) i) = (∑ i ∈ S, p i) - ∑ i ∈ S, q i := by
    simp only [Pi.sub_apply,sum_sub_distrib]
  rw [costError,max_le_iff]
  unfold leftover
  constructor
  · rintro ⟨hl,hr⟩ S
    have hu := high (p-q) S
    have hv := high (q-p) S
    rw [he] at hu hv
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    obtain ⟨S,hS⟩ := attained (q-p)
    obtain ⟨T,hT⟩ := attained (p-q)
    rw [he] at hS hT
    constructor
    · linarith only [hS,(abs_le.mp (h S)).1]
    · linarith only [hT,(abs_le.mp (h T)).2]

def drift (C C' : Costs V) (X X' : Allowance) :=
  max (costError C.second C'.second X.flag X'.flag)
    (costError (allCost C) (allCost C') (funds X) (funds X'))

theorem drift_iff : drift C C' X X' ≤ ε ↔ Change C C' X X' ε := by
  rw [drift,max_le_iff,costError_iff,costError_iff]
  exact ⟨fun h ↦ ⟨(abs_nonneg _).trans (h.1 ∅),h.1,h.2⟩,
    fun h ↦ ⟨h.flag,h.joint⟩⟩

end Surplus

section SpectrumCost

variable {d k : ℕ} {s u : Spectrum d} {L : ℝ}
    {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)}

structure Limit (s : Spectrum d) (L : ℝ) : Prop where
  nn : 0 ≤ L
  point : ∀ i, 1 ≤ L * s.exponent i
  flag : ∀ i j, i < j → 1 ≤ L * (s.exponent j - s.exponent i)

theorem Limit.cap (h : Limit s L) (u : Spectrum d) : Cap L s.cost u.cost where
  nn := h.nn
  first := by
    rintro (i | j)
    · exact Or.inr (h.point i)
    · exact Or.inl ⟨rfl,rfl⟩
  second := by
    rintro (i | j)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (h.flag _ _ (ordered j))

theorem limit_exists (s : Spectrum d) : ∃ L : ℝ, Limit s L := by
  let w : Col d → ℝ := allCost s.cost
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i ↦ 1 / w i)).bddAbove
  refine ⟨max 0 L,le_max_left _ _,?_,?_⟩
  · intro i
    apply (div_le_iff₀ (s.pos i)).mp
    apply le_trans _ (le_max_right (0:ℝ) L)
    have h : w (Sum.inl i) = s.exponent i := by
      change s.exponent i + 0 = _
      simp
    rw [← h]
    exact hL (mem_range_self (Sum.inl i))
  · intro i j hij
    apply (div_le_iff₀ (sub_pos.mpr (s.inc hij))).mp
    apply le_trans _ (le_max_right (0:ℝ) L)
    let b : Root d := ⟨(i,j),hij⟩
    have h : w (Sum.inr b) = s.exponent j - s.exponent i := by
      change 0 + (s.exponent j - s.exponent i) = _
      simp
    rw [← h]
    exact hL (mem_range_self (Sum.inr b))

def deviation (s : Spectrum d) (X : Allowance) (u : Spectrum d) (Y : Allowance) :=
  drift s.cost u.cost X Y

lemma uniform_error (hu : Domain U) (h : onChart H U) (hl : Limit s L)
    (X : Allowance) (u : Spectrum d) (Y : Allowance) :
    |reading H U u Y - reading H U s X| ≤ L * deviation s X u Y :=
  chart_error hu h (hl.cap u) (drift_iff.mp le_rfl)

end SpectrumCost

section Sharp

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

variable [Fintype V] {I : Finset V → Prop}

/-- A point column at the lowest charge makes the coefficient L sharp
throughout the first linear piece. -/
lemma first_piece (h₀ : I ∅) {i : V} (hi : I {i}) (hl : 0 ≤ L)
    (hC : ∀ j, 1 ≤ L * allCost C j)
    (he : L * C.first i = 1) (hf : C.second i = 0)
    (hx : X.point ≤ C.first i) (hy : X.flag = 0) :
    value C I X = L * X.point := by
  apply le_antisymm
  · apply offer_upper C X h₀
    refine ⟨L,L,hl,le_rfl,?_⟩
    intro S _
    have hg : gain (C.quote L L) 1 S ≤ 0 := by
      apply sum_nonpos
      intro j _
      apply sub_nonpos.mpr
      simpa only [allCost,mul_add,Costs.quote] using hC j
    simpa only [Allowance.spend,hy,mul_zero,add_zero] using add_le_add_right hg (X.spend L L)
  · apply offer_lower
    rintro u ⟨A,B,hA,hB,hu⟩
    rcases le_total L A with ha|ha
    · refine (mul_le_mul_of_nonneg_right ha X.left).trans ?_
      simpa only [Allowance.spend,hy,mul_zero,add_zero,gain,sum_empty] using hu ∅ h₀
    · have h := hu {i} hi
      simp only [gain,sum_singleton,Allowance.spend,Costs.quote,hy,hf,mul_zero,add_zero] at h
      linarith only [h,he,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]

theorem sharp (h₀ : I ∅) {i : V} (hi : I {i}) (hl : 0 ≤ L)
    (hC : ∀ j, 1 ≤ L * allCost C j)
    (he : L * C.first i = 1) (hf : C.second i = 0)
    (hx : X.point ≤ C.first i) (hy : X.flag = 0)
    (hx' : X'.point ≤ C.first i) (hy' : X'.flag = 0) :
    |value C I X' - value C I X| = L * drift C C X X' := by
  have h (p : V → ℝ) (x y : ℝ) : costError p p x y = |y-x| := by
    simp only [costError,sub_self,surplus,Pi.zero_apply,max_self,sum_const_zero,zero_sub,add_zero]
    rw [abs_eq_max_neg,max_comm]
  rw [first_piece h₀ hi hl hC he hf hx hy,first_piece h₀ hi hl hC he hf hx' hy',
    ← mul_sub,abs_mul,abs_of_nonneg hl,drift,h,h]
  simp only [funds,hy,hy',sub_self,abs_zero,add_zero,max_eq_right (abs_nonneg (X'.point - X.point))]

end Sharp

end Readings
end
