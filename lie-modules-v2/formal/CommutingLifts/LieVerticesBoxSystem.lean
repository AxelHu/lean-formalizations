module
public import CommutingLifts.LieVerticesBoxFixed

/-!
# Mixed permutation complexes with prescribed degrees on all fixed sets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction
namespace Box

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Field K] (P : Subgroup G)

/-- A finite based complex with a permuted homogeneous basis. -/
structure System (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] where
  w : X → ℤ
  d : Matrix X X K
  hw : ∀ (g : G) i, w (g • i) = w i
  hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j
  step : Step w d
  square : d*d = 0

namespace System
variable [Fintype X] [Fintype Y] (a : System G K X) (b : System G K Y)
  [DecidableEq X] [DecidableEq Y]

def At (P : Subgroup G) (n : ℤ) :=
  Concentrated (fun i : fixedPoints P X => a.w i.val) (restriction P a.d) n

def adjust (k : ℤ) : System G K X where
  w i := a.w i + k
  d := a.d
  hw g i := congrArg (· + k) (a.hw g i)
  hd := a.hd
  step i j h := a.step i j (fun h' => h (by change a.w i + k + 1 = a.w j + k; omega))
  square := a.square

theorem at_adjust {n : ℤ} (c : a.At P n) (k : ℤ) : (a.adjust k).At P (n+k) :=
  shift k c

def sum : System G K (X ⊕ Y) where
  w := Sum.elim a.w b.w
  d := blocks a.d b.d
  hw g
    | .inl i => a.hw g i
    | .inr j => b.hw g j
  hd g
    | .inl i, .inl j => a.hd g i j
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr i, .inr j => b.hd g i j
  step := blocks_step a.step b.step
  square := blocks_square a.square b.square

def prod : System G K (X × Y) where
  w := weight a.w b.w
  d := total a.w a.d b.d
  hw g i := congrArg₂ (· + ·) (a.hw g i.1) (b.hw g i.2)
  hd := by
    rintro g ⟨i,j⟩ ⟨k,l⟩
    change total a.w a.d b.d (g • i,g • j) (g • k,g • l) = _
    have h₁ : g • j = g • l ↔ j = l := (toPerm g : Equiv.Perm Y).injective.eq_iff
    have h₂ : g • i = g • k ↔ i = k := (toPerm g : Equiv.Perm X).injective.eq_iff
    simp only [total,Matrix.add_apply,kronecker_apply,Matrix.one_apply,sign,diagonal_apply,
      a.hw,a.hd,b.hd,h₁,h₂]
  step := Box.step a.step b.step
  square := Box.square a.step a.square b.square

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}
  (grp : IsPGroup p P) {n m : ℤ}

omit [Fintype G] [DecidableEq X] in
omit [CharP K p] [Fact p.Prime] in
theorem step_at :
    Step (fun i : fixedPoints P X => a.w i.val) (restriction P a.d) :=
  fun i j => a.step i.val j.val

omit [Fintype G] in
include grp in
theorem at_sum (c : a.At P n) (v : b.At P n) : (a.sum b).At P n := by
  have h := together (a.step_at (P := P)) (restricted_square grp a.hd a.square) c
    (b.step_at (P := P)) (restricted_square grp b.hd b.square) v
  exact relabel (pieces P) (pieces_entries P a.d b.d)
    (by rintro (i|i) <;> rfl) h

omit [Fintype G] in
include grp in
theorem at_prod (c : a.At P n) (v : b.At P m) : (a.prod b).At P (n+m) := by
  have h := tensor (a.step_at (P := P)) (restricted_square grp a.hd a.square) c
    (b.step_at (P := P)) (restricted_square grp b.hd b.square) v
  exact relabel (pair P) (pair_entries P a.w a.d b.d) (fun _ => rfl) h

end System
end Box

end LieVertices

end
end CommutingLifts
