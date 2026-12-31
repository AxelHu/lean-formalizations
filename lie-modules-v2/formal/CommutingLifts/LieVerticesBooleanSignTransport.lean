module

public import CommutingLifts.LieVerticesBooleanSignRelabel

/-!
# Transport of an integral scalar through a square of cochain permutations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

variable {K A B : Type} [Field K] [Fintype A] [Fintype B]
    {d : Matrix A A K} {e : Matrix B B K}

/-- Scalar action survives relabelling of the complex. The two side
permutations need only intertwine through the displayed basis equivalence. -/
theorem transport (s : A ≃ B) (hs : ∀ i j, e (s i) (s j) = d i j)
    (p : A ≃ A) (q : B ≃ B)
    (hp : ∀ i j, d (p i) (p j) = d i j) (hq : ∀ i j, e (q i) (q j) = e i j)
    (comm : ∀ i, q (s i) = s (p i)) (n : ℤ)
    (u : (Move.hom p hp).toLinearMap = n • LinearMap.id) :
    (Move.hom q hq).toLinearMap = n • LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (Move.hom s hs).surjective v
  have h : Move.hom p hp x = n • x := LinearMap.congr_fun u x
  refine (Move.square s hs p q s hp hq hs comm x).trans ?_
  rw [h,map_zsmul]
  rfl

variable {T : Type} [Group T] [DecidableEq A]

theorem rho_scalar (s : T →* Perm A) (hs : ∀ g i j, d (s g i) (s g j) = d i j)
    (sq : d*d = 0) (g : T) (n : ℤ)
    (h : (Move.hom (s g) (hs g)).toLinearMap = n • LinearMap.id) :
    rho s hs sq g = n • LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact (Move.rho_eq s hs sq g v).trans (LinearMap.congr_fun h v)

end
end CommutingLifts.LieVertices.BooleanSign
