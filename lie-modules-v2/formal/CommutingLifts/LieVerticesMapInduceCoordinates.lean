module

public import CommutingLifts.LieVerticesMapInduceSupport

/-!
# Coset coordinates and reconstruction by translates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G B : Type} [CommRing R] [Group G] [AddCommGroup B] [Module R B]
    {P : Subgroup G} (σ : Representation R P B)

/-- The inverse representative is dictated by the right translation action. -/
def readAt (q : G ⧸ P) : induced σ →ₗ[R] B :=
  (LinearMap.proj (rep q)⁻¹).comp (induced σ).subtype

theorem read_ext {x y : induced σ} (h : ∀ q : G ⧸ P, readAt σ q x = readAt σ q y) : x = y := by
  apply Subtype.ext
  funext g
  let c : P := ⟨_, LieVertices.difference g⁻¹⟩
  let q : G ⧸ P := QuotientGroup.mk (g⁻¹ : G)
  have he : g = c.val * (rep q)⁻¹ := by simp [c,q]
  rw [he,x.property c,y.property c]
  exact congrArg (σ c) (h q)

theorem read_seed (r q : G ⧸ P) (x : B) :
    readAt σ r (act σ (rep q) (seed σ x)) = if r = q then x else 0 := by
  change (seed σ x).val ((rep r)⁻¹ * rep q) = _
  by_cases h : r = q
  · subst q
    rw [inv_mul_cancel, seed_one, ite_eq_left rfl]
  have hh : (rep r)⁻¹ * rep q ∉ P := by
    intro he
    exact h (by simpa only [rep_mk] using QuotientGroup.eq.mpr he)
  rw [seed_apply,dite_eq_right hh,ite_eq_right h]

variable [Fintype G]

def rebuild (x : G ⧸ P → B) : induced σ := ∑ q, act σ (rep q) (seed σ (x q))

theorem read_rebuild (x : G ⧸ P → B) (r : G ⧸ P) : readAt σ r (rebuild σ x) = x r := by
  rw [rebuild,map_sum]
  simp [read_seed]

theorem rebuild_read (x : induced σ) : rebuild σ (fun q => readAt σ q x) = x :=
  read_ext σ (fun r => read_rebuild σ _ r)

def coordinates : induced σ ≃ₗ[R] (G ⧸ P → B) where
  toFun x q := readAt σ q x
  invFun := rebuild σ
  left_inv := rebuild_read σ
  right_inv x := funext (read_rebuild σ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end CommutingLifts.LieVertices.MapInduce
