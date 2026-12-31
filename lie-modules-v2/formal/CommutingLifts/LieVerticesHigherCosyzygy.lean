module

public import CommutingLifts.LieVerticesHigherShortExact

/-!
# Shapiro via a simultaneous projection on all cosets
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Shapiro

open Norms

variable {P : Subgroup G} (ρ : Rep R P A)

def slice (R : Type) [CommRing R] [Module R A] (P : Subgroup G) (g : G) :
    (G → A) →ₗ[R] (P → A) where
  toFun x h := x (h.val*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_move (x : G → A) (h : P) (g : G) :
    slice R P (h.val*g) x = coind R P A h (slice R P g x) :=
  funext fun b => congrArg x (mul_assoc b.val h.val g).symm

/-- The cosyzygy projection is applied separately on each right coset. -/
def project : (G → A) →ₗ[R] induced (shift ρ) where
  toFun x := ⟨fun g => erase ρ (slice R P g x),fun h g => by
    dsimp only
    rw [slice_move,erase_equivariant]⟩
  map_add' x y := Subtype.ext (funext fun g =>
    (congrArg (erase ρ) (map_add (slice R P g) x y)).trans (map_add _ _ _))
  map_smul' r x := Subtype.ext (funext fun g =>
    (congrArg (erase ρ) (map_smul (slice R P g) r x)).trans (map_smul _ _ _))

theorem project_move : Equivariant (coind R G A) (act (shift ρ)) (project ρ) := by
  intro g x
  apply Subtype.ext
  funext t
  exact congrArg (erase ρ) (funext fun h => congrArg x (mul_assoc h.val t g))

theorem project_exact (x : G → A) :
    project ρ x = 0 ↔ ∃ z : induced ρ, z.val = x := by
  constructor
  · intro hx
    refine ⟨⟨x,?_⟩,rfl⟩
    intro h g
    have hz : erase ρ (slice R P g x) = 0 := congrFun (congrArg Subtype.val hx) g
    have he : ρ h (x (1*g)) = x (h.val*g) := congrFun (erase_kernel ρ hz) h
    rwa [one_mul,eq_comm] at he
  rintro ⟨z,rfl⟩
  apply Subtype.ext
  funext g
  have he : slice R P g z.val = insert ρ (z.val g) := funext fun h => z.property h g
  exact (congrArg (erase ρ) he).trans (erase_insert ρ _)

end Shapiro

end
end CommutingLifts.LieVertices.Higher
