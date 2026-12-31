module
public import CommutingLifts.LieVerticesGreenDoubleRead
public import CommutingLifts.LieVerticesFlagTrack

/-!
# Permutations, block cycles and their restrictions in the two complexes.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {d : Matrix X X K} {e : Matrix Y Y K} {D : Matrix Z Z K}

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem perm_pair (q : X ⊕ Y ≃ Z) (u : Equiv.Perm X) (v : Equiv.Perm Y) (w : Equiv.Perm Z)
    (h₁ : ∀ x, w (q (.inl x)) = q (.inl (u x)))
    (h₂ : ∀ y, w (q (.inr y)) = q (.inr (v y))) :
    ∀ i j, perm K w (q i) (q j) = Box.blocks (perm K u) (perm K v) i j := by
  rintro (i|i) (j|j) <;> simp [Box.blocks,perm,h₁,h₂]

def blockCycle (x : cycles d) (y : cycles e) : cycles (Box.blocks d e) :=
  ⟨Box.blocks x.val y.val,by
    change Box.blocks d e * Box.blocks x.val y.val = Box.blocks x.val y.val * Box.blocks d e
    rw [Box.blocks_mul,Box.blocks_mul,cycle x,cycle y]⟩

end Green

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}
    (gp : IsPGroup p P) (a : Box.System G K X) (b : Box.System G K Y)

def big : Double (a.sum b).d a.d b.d where
  key := Equiv.refl _
  entries := fun _ _ => rfl
  sq := (a.sum b).square
  first := a.square
  second := b.square

def small : Double (restriction P (a.sum b).d) (restriction P a.d) (restriction P b.d) where
  key := Box.pieces P
  entries := Box.pieces_entries P a.d b.d
  sq := restricted_square gp (a.sum b).hd (a.sum b).square
  first := restricted_square gp a.hd a.square
  second := restricted_square gp b.hd b.square

variable {M N T : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup T] [Module K T]

theorem big_move (f : a.H ≃ₗ[K] M) (g : b.H ≃ₗ[K] N) (s : G) (v : M × N) :
    read (a.sum b).square ((big a b).pair f g)
      (cyclePerm (toPerm s) ((a.sum b).hd s)) v =
        (read a.square f (cyclePerm (toPerm s) (a.hd s)) v.1,
         read b.square g (cyclePerm (toPerm s) (b.hd s)) v.2) :=
  (big a b).read_pair f g _ _ _ (perm_pair _ (toPerm s) (toPerm s) (toPerm s)
    (fun _ => rfl) (fun _ => rfl)) v

theorem small_move (f : Homology (lin (restriction P a.d)) ≃ₗ[K] M)
    (g : Homology (lin (restriction P b.d)) ≃ₗ[K] N) (s : NormGroup P) (v : M × N) :
    read (restricted_square gp (a.sum b).hd (a.sum b).square) ((small gp a b).pair f g)
      (cyclePerm (localPerm _ s) (local_entries (a.sum b).hd s)) v =
        (read (restricted_square gp a.hd a.square) f
          (cyclePerm (localPerm _ s) (local_entries a.hd s)) v.1,
         read (restricted_square gp b.hd b.square) g
          (cyclePerm (localPerm _ s) (local_entries b.hd s)) v.2) :=
  (small gp a b).read_pair f g _ _ _ (perm_pair _ (localPerm X s)
    (localPerm Y s) (localPerm (X ⊕ Y) s) (fun _ => rfl) (fun _ => rfl)) v

end Green

end LieVertices

end
end CommutingLifts
