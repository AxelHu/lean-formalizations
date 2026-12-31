module
public import CommutingLifts.LieVerticesFlagTrack

/-!
# A tracked comparison is linear over the given field, including over non-prime fields.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Actual

variable (K : Type) [Field K] (G M : Type) [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

def homothety (r : K) : invariantRing G (End K M) :=
  invariantEquiv K G M (r • 1)

theorem homothety_val (r : K) : (homothety K G M r).val = r • 1 := rfl

end Actual

open Module Differential Actual MulAction
namespace FlagAction
open Cancellation

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

attribute [local instance] action

variable {d : Matrix X X K} {P : Subgroup G} [Fintype G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)
    {A Y : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    (b : Homology (lin d) ≃ₗ[K] A)
    (u : Homology (lin (restriction P d)) ≃ₗ[K] Y)

def constantMap (d : Matrix X X K) (r : K) : cycles d :=
  ⟨r • 1,by
    change d * (r • (1 : Matrix X X K)) = (r • (1 : Matrix X X K)) * d
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]⟩

omit [Fintype G] in
theorem read_constant (r : K) : read sq b (constantMap d r) = r • 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := b.surjective y
  obtain ⟨x,rfl⟩ := (boundaries (lin d)).mkQ_surjective u
  rw [read_mk,LinearMap.smul_apply,one_apply_eq_self,← map_smul,← map_smul]
  congr 2
  apply Subtype.ext
  change lin (r • (1 : Matrix X X K)) x.val = r • x.val
  unfold lin
  rw [map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self]

theorem Tracks.scalar {c : Model K P A Y} (h : Tracks hp hd sq b u c) (r : K) :
    c.realize (localize P (homothety K G A r)) = homothety K (Weyl P) Y r := by
  apply Subtype.ext
  change c.iso (br P (restrict P (homothety K G A r))) = _
  refine (h (constantMap d r) ?_ _ (read_constant sq b r).symm
    (constantMap _ r) ?_).trans (read_constant _ u _)
  · intro g
    apply fixes (d := (constantMap d r).val)
    intro a i j
    simp only [constantMap,Matrix.smul_apply,Matrix.one_apply]
    simp only [(MulAction.injective a).eq_iff]
  · ext i j
    simp [constantMap,restriction,Matrix.one_apply,Subtype.ext_iff]

end FlagAction

end LieVertices

end
end CommutingLifts
