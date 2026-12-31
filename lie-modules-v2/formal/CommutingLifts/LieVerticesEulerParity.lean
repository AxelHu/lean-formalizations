module
public import CommutingLifts.LieVerticesEulerSign
public import CommutingLifts.LieVerticesEulerCells

/-!
# Equivariant Euler trace on a permuted graded basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

variable {X : Type} [Fintype X] [DecidableEq X] {d : Matrix X X K}
    {w : X → ℤ} {n : ℤ} (r : Retraction (lin d))

variable {G : Type} [Group G] [MulAction G X] (a : Box.System G K X)

open Box.System

theorem shift_commute (g : G) :
    lin a.d * (rotate (K := K) g).toLinearMap =
      (rotate (K := K) g).toLinearMap * lin a.d := by
  apply LinearMap.ext
  intro v
  exact Move.intertwine (toPerm g) (a.hd g) v

def signed (g : G) : End K (X → K) :=
  lin (Box.sign a.w K) * (rotate g).toLinearMap

theorem anti (g : G) : lin a.d * signed a g + signed a g * lin a.d = 0 := by
  have h : lin a.d * lin (Box.sign a.w K) + lin (Box.sign a.w K) * lin a.d = 0 := by
    unfold lin
    rw [← map_mul,← map_mul,← map_add,Box.sign_d a.step,map_zero]
  rw [signed,← mul_assoc,mul_assoc (lin (Box.sign _ _)),← shift_commute,
    ← mul_assoc,← add_mul,h,zero_mul]

theorem homology (hn : Concentrated a.w a.d n) (g : G) :
    LinearMap.trace K (X → K) (signed a g) =
      (-1 : K)^n * LinearMap.trace K a.H (a.rep g) := by
  obtain ⟨t⟩ := Retraction.exists_retraction (lin_sq a.square)
  have he : t.π.comp ((signed a g).comp t.ι) = (-1 : K)^n • a.rep g := by
    apply LinearMap.ext
    intro v
    change t.π (lin (Box.sign a.w K) (rotate g (t.ι v))) = (-1 : K)^n • a.rep g v
    rw [on_cycles t a.step hn (a.closes g _ (t.closed v)),← a.move t g _ (t.closed v),t.retract]
  rw [contract t _ (anti a g),he,map_smul,smul_eq_mul]

end Euler

end LieVertices

end
end CommutingLifts
