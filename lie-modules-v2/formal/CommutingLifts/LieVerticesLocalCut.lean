module
public import CommutingLifts.LieVerticesFlagTrack

/-!
# Cutting arbitrary normalizer matrices in a basis permuted only by the tested subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X


def cut (P : Subgroup G) [MulAction P X] (x : M) :
    Matrix (fixedPoints P X) (fixedPoints P X) K := x.submatrix Subtype.val Subtype.val

/-- An intertwiner, allowing an automorphism of the indexing subgroup. -/
def Moves (P : Subgroup G) [MulAction P X] (x : M) : Prop :=
  (∀ a : P, ∃ b : P, ∀ i j : X, x (a • i) (b • j) = x i j) ∧
  (∀ b : P, ∃ a : P, ∀ i j : X, x (a • i) (b • j) = x i j)

omit [Fintype X] [DecidableEq X] [Field K] in
theorem stable {x : M} (h : ∀ (a : P) i j, x (a • i) (a • j) = x i j) :
    Moves P x := ⟨fun a => ⟨a,h a⟩,fun a => ⟨a,h a⟩⟩

omit [DecidableEq X] in
theorem Moves.mul {x y : M} (hx : Moves P x) (hy : Moves P y) : Moves P (x*y) := by
  have combine (a b c : P) (u : ∀ i j : X, x (a • i) (b • j) = x i j)
      (v : ∀ i j : X, y (b • i) (c • j) = y i j) (i j : X) :
      (x*y) (a • i) (c • j) = (x*y) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (toPerm (β := X) b)
      (fun t => x (a • i) t * y t (c • j))]
    exact sum_congr rfl fun t _ => congrArg₂ (· * ·) (u i t) (v t j)
  constructor
  · intro a
    obtain ⟨b,hb⟩ := hx.1 a
    obtain ⟨c,hc⟩ := hy.1 b
    exact ⟨c,combine a b c hb hc⟩
  · intro c
    obtain ⟨b,hb⟩ := hy.2 c
    obtain ⟨a,ha⟩ := hx.2 b
    exact ⟨a,combine a b c ha hb⟩

omit [Fintype X] in
theorem cut_one : cut P (1 : M) = 1 := by
  ext i j
  simp [cut,Matrix.one_apply,Subtype.val_inj]

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

omit [DecidableEq X] in
include hp in
theorem cut_mul {x y : M} (hx : Moves P x) (hy : Moves P y) :
    cut P (x*y) = cut P x * cut P y := by
  ext i j
  change (x*y) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Moving.sum_fixed hp (fun t => x i.val t * y t j.val)
  intro a t
  obtain ⟨b,hb⟩ := hx.2 a
  obtain ⟨c,hc⟩ := hy.1 a
  have e := hb i.val t
  have f := hc t j.val
  rw [i.property b] at e
  rw [j.property c] at f
  rw [e,f]

omit [DecidableEq X] in
include hp in
theorem cut_square {d : M} (hd : Moves P d) (sq : d*d = 0) :
    cut P d * cut P d = 0 := by rw [← cut_mul hp hd hd,sq]; rfl

end LocalBasis

end LieVertices

end
end CommutingLifts
