import FlagTiles.Physical

/-! # Finite chart menus and two-way lists -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Patches

variable {Ω J E V L : Type*} {B : Set Ω} {u : Ω → E} {j : Ω → J} {Q : Ω → V} {R : Ω → L}
    {c : ℝ}

open Finset

theorem forget_index (h : ∀ k : J, MeshCounts.On (B ∩ {x | j x = k}) u Q R c) :
    MeshCounts.On B u (Angular.pair j Q) R c := by
  rintro y ⟨k,q⟩
  obtain ⟨s,hs,he⟩ := h k y q
  refine ⟨s,hs,?_⟩
  intro x hx h'
  obtain ⟨hk,hq⟩ := Prod.mk.inj h'
  exact he x ⟨hx.1,hx.2,hk⟩ hq

theorem add_index [Fintype J] [Nonempty J]
    (h : ∀ k : J, MeshCounts.On (B ∩ {x | j x = k}) u R Q c) :
    MeshCounts.On B u R (Angular.pair j Q) (log (Fintype.card J) + c) := by
  intro y r
  choose s hs he using fun k ↦ h k y r
  refine ⟨univ.biUnion fun k ↦ (s k).image (Prod.mk k),?_,?_⟩
  · have hp : 0 < (Fintype.card J:ℝ) := by positivity
    rw [Real.exp_add,Real.exp_log hp]
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have hl (k : J) : (((s k).image (Prod.mk k)).card:ℝ) ≤ exp c :=
      (Nat.cast_le.mpr card_image_le).trans (hs k)
    exact (sum_le_sum fun k _ ↦ hl k).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  · intro x hx hr
    exact mem_biUnion.mpr ⟨j x,mem_univ _,mem_image.mpr
      ⟨Q x,he _ x ⟨hx.1,hx.2,rfl⟩ hr,rfl⟩⟩

end Patches

section Conversion

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}
variable {Ω E : Type*} {F G : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
variable {J : Type*} [Fintype J] [Nonempty J] {l : Ω → J} {G₀ : E → J → Frame d}

def absCost (d : ℕ) (C H : ℝ) := price d (1+H*(factor d C * diameter d))

def localCost (d n : ℕ) (C H : ℝ) :=
  log n + price d (factor d C * (1+H*diameter d))

/-- The chart index may be selected separately on the two tails.
The transition matrix is known from the conditioning record and this
index. The diagonal of the actual word is allowed to be signed. -/
theorem conversion (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (G₀ (v x) (l x)) (F x) (G x) C)
    (h₁ : ∀ x ∈ B, Gap (stack (a (v x)) t) s H)
    (h₂ : ∀ x ∈ B, Gap s (stack (a (v x)) t) H)
    (hs : Shrinks t) (hc : 0 ≤ C) (hh : 0 ≤ H) :
    let R := fun x ↦ mesh s (F x)
    let D := Angular.pair l (fun x ↦ mesh t (G x))
    MeshCounts.On B v R D (localCost d (Fintype.card J) C H) ∧
    MeshCounts.On B v D R (absCost d C H) := by
  constructor
  · apply add_index
    intro k
    refine conditional (mul_nonneg (factor_nn _ _) (add_nonneg zero_le_one
      (mul_nonneg hh (diameter_nn _)))) (fun x hx ↦ scale_lower t (h x hx.1).localChart) ?_
    rintro x ⟨hx,hkx⟩ y ⟨hy,hky⟩ he hR
    have hl : l x = l y := Eq.trans hkx (Eq.symm hky)
    have hy' := h y hy
    rw [← he,← hl] at hy'
    exact from_output (h x hx) hy' hR (h₂ x hx) hs hc hh
  · apply forget_index
    intro k
    refine conditional (add_nonneg zero_le_one (mul_nonneg hh
      (mul_nonneg (factor_nn _ _) (diameter_nn _)))) (fun x hx ↦ scale_lower s (h x hx.1).initial) ?_
    rintro x ⟨hx,hkx⟩ y ⟨hy,hky⟩ he hD
    have hl : l x = l y := Eq.trans hkx (Eq.symm hky)
    have hy' := h y hy
    rw [← he,← hl] at hy'
    exact to_output (h x hx) hy' hD (h₁ x hx) hs hc hh

end Conversion

end FlagTiles
end
