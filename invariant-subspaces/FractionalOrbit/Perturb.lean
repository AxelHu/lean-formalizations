module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


open scoped BigOperators
namespace DotExplore.Packing

/-- Finite rational inequality systems: move along a tight-kernel direction until
the first new inequality becomes tight. This avoids a real-polytope or
compactness theorem; boundedness is expressed as the property that every
nonzero direction has a positive coefficient in some inequality. -/
theorem select_full_tight {C X : Type*} [Fintype C] [AddCommGroup X] [Module ℚ X]
    (L : C → X →ₗ[ℚ] ℚ) (b : C → ℚ) (O : X →ₗ[ℚ] ℚ)
    (hbounded : ∀ z : X, z ≠ 0 → ∃ c, 0 < L c z)
    (x0 : X) (hx0 : ∀ c, L c x0 ≤ b c) :
    ∃ x : X, (∀ c, L c x ≤ b c) ∧ O x0 ≤ O x ∧
      ∀ y : X, (∀ c, L c x = b c → L c y = 0) → y = 0 := by
  classical
  let active : X → Finset C := fun x => Finset.univ.filter (fun c => L c x = b c)
  let P : ℕ → Prop := fun n => ∃ x : X, (∀ c, L c x ≤ b c) ∧
    O x0 ≤ O x ∧ (active x).card = n
  have hbcard (x : X) : (active x).card ≤ Fintype.card C := Finset.card_le_univ _
  have hinit : P (active x0).card := ⟨x0, hx0, le_rfl, rfl⟩
  let n := Nat.findGreatest P (Fintype.card C)
  have hn : P n := Nat.findGreatest_spec (hbcard x0) hinit
  obtain ⟨x, hx, hOx, hn⟩ := hn
  refine ⟨x, hx, hOx, ?_⟩
  intro y hy
  by_contra hy0
  let z : X := if 0 ≤ O y then y else -y
  have hz0 : z ≠ 0 := by
    by_cases h : 0 ≤ O y <;> simp [z, h, hy0]
  have hOz : 0 ≤ O z := by
    by_cases h : 0 ≤ O y
    · simp [z, h]
    · simp [z, h]
      linarith
  have hz : ∀ c, L c x = b c → L c z = 0 := by
    intro c hc
    by_cases h : 0 ≤ O y <;> simp [z, h, hy c hc]
  let positive : Finset C := Finset.univ.filter (fun c => 0 < L c z)
  have hposne : positive.Nonempty := by
    obtain ⟨c, hc⟩ := hbounded z hz0
    exact ⟨c, by simp [positive, hc]⟩
  let ratio : C → ℚ := fun c => (b c - L c x) / L c z
  let ratios : Finset ℚ := positive.image ratio
  have hratios : ratios.Nonempty := hposne.image _
  let q := ratios.min' hratios
  have hqmem : q ∈ ratios := Finset.min'_mem _ _
  obtain ⟨c0, hc0, heq⟩ := Finset.mem_image.mp hqmem
  have hpositive (c : C) (hc : c ∈ positive) : 0 < L c z :=
    (Finset.mem_filter.mp hc).2
  have hslack (c : C) (hc : c ∈ positive) : L c x < b c := by
    apply lt_of_le_of_ne (hx c)
    intro he
    have hh := hz c he
    linarith [hpositive c hc]
  have hq : 0 < q := by
    rw [← heq]
    exact div_pos (sub_pos.mpr (hslack c0 hc0)) (hpositive c0 hc0)
  let x' := x + q • z
  have hL (c : C) : L c x' = L c x + q * L c z := by
    simp [x', smul_eq_mul]
  have hx' : ∀ c, L c x' ≤ b c := by
    intro c
    rw [hL]
    by_cases hc : 0 < L c z
    · have hcm : c ∈ positive := by simp [positive, hc]
      have hqle : q ≤ ratio c := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, hcm, rfl⟩)
      have hh := (le_div_iff₀ hc).1 hqle
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hc)
      linarith [hx c]
  have hO' : O x0 ≤ O x' := by
    simp only [x', map_add, map_smul, smul_eq_mul]
    linarith [mul_nonneg hq.le hOz]
  have hsub : active x ⊆ active x' := by
    intro c hc
    have hct : L c x = b c := (Finset.mem_filter.mp hc).2
    have he' : L c x' = b c := by rw [hL, hz c hct, mul_zero, add_zero, hct]
    simp [active, he']
  have he0 : L c0 x' = b c0 := by
    rw [hL, ← heq]
    dsimp [ratio]
    rw [div_mul_cancel₀ _ (hpositive c0 hc0).ne']
    ring
  have hc0new : c0 ∈ active x' := by simp [active, he0]
  have hc0old : c0 ∉ active x := by
    intro hh
    have hh' := (Finset.mem_filter.mp hh).2
    linarith [hslack c0 hc0]
  have hss : active x ⊂ active x' := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun he => hc0old (he.symm ▸ hc0new)⟩
  have hinc := Finset.card_lt_card hss
  have hn' : (active x').card ≤ n := Nat.le_findGreatest (hbcard x')
    (show P (active x').card from ⟨x', hx', hO', rfl⟩)
  omega

end DotExplore.Packing

end
