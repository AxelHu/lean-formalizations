module
public import CommutingLifts.LieVerticesDetectionBoard

/-!
# Off-diagonal maps between permutation modules and their fixed matrices.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Matrix FlagAction
namespace Detection

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P Q : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]

attribute [local instance] FlagAction.action

local notation "C" => X ⊕ Y
local notation "Z" => Matrix (X ⊕ Y) (X ⊕ Y) K


def Intertwines (P : Subgroup G) (f : Matrix Y X K) : Prop :=
  ∀ (g : P) i j, f (g • i) (g • j) = f i j

def part (Q : Subgroup G) (f : Matrix Y X K) : Matrix (fixedPoints Q Y) (fixedPoints Q X) K :=
  f.submatrix Subtype.val Subtype.val

def arrow (f : Matrix Y X K) : Z := fromBlocks 0 0 f 0
def source (X Y K : Type) [DecidableEq X] [Field K] :
    Matrix (X ⊕ Y) (X ⊕ Y) K := fromBlocks 1 0 0 0
def target (X Y K : Type) [DecidableEq Y] [Field K] :
    Matrix (X ⊕ Y) (X ⊕ Y) K := fromBlocks 0 0 0 1

omit [Fact p.Prime] [CharP K p] in
theorem invariant (A : Z) (h : ∀ (g : P) i j, A (g • i) (g • j) = A i j) (g : P) :
    g • A = A := Matrix.ext (fun i j => h g⁻¹ i j)

variable {f : Matrix Y X K}

omit [Fact p.Prime] [CharP K p] in
theorem arrow_invariant (h : Intertwines P f) (g : P) : g • arrow f = arrow f := by
  apply invariant _ _ g
  rintro a (i|i) (j|j) <;> first | rfl | exact h a i j

omit [Fact p.Prime] [CharP K p] in
theorem source_invariant (g : P) : g • source X Y K = source X Y K := by
  apply invariant _ _ g
  rintro a (i|i) (j|j) <;> try rfl
  change (1 : Matrix X X K) (a • i) (a • j) = (1 : Matrix X X K) i j
  simp [Matrix.one_apply]

omit [Fact p.Prime] [CharP K p] in
theorem target_invariant (g : P) : g • target X Y K = target X Y K := by
  apply invariant _ _ g
  rintro a (i|i) (j|j) <;> try rfl
  change (1 : Matrix Y Y K) (a • i) (a • j) = (1 : Matrix Y Y K) i j
  simp [Matrix.one_apply]

theorem pick_arrow (hp : IsPGroup p P) (h : Intertwines P f) :
    board K X Y hp ⟨arrow f,arrow_invariant h⟩ = arrow (part P f) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem pick_source (hp : IsPGroup p P) :
    board K X Y hp ⟨source X Y K,source_invariant⟩ = source (fixedPoints P X) (fixedPoints P Y) K := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (1 : Matrix X X K) i.val j.val = (1 : Matrix (fixedPoints P X) (fixedPoints P X) K) i j
      simp only [Matrix.one_apply,Subtype.val_inj]
    | inr => rfl
  | inr => cases j <;> rfl

theorem pick_target (hp : IsPGroup p P) :
    board K X Y hp ⟨target X Y K,target_invariant⟩ = target (fixedPoints P X) (fixedPoints P Y) K := by
  ext i j
  cases i with
  | inr i =>
    cases j with
    | inr j =>
      change (1 : Matrix Y Y K) i.val j.val = (1 : Matrix (fixedPoints P Y) (fixedPoints P Y) K) i j
      simp only [Matrix.one_apply,Subtype.val_inj]
    | inl => rfl
  | inl => cases j <;> rfl

end Detection

end LieVertices

end
end CommutingLifts
