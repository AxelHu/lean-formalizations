module
public import CommutingLifts.LieVerticesGreenBoardMoves
public import CommutingLifts.LieVerticesFlagScalar

/-!
# Match a pair of commuting chain maps on global and fixed coordinates.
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

namespace Double

variable (a : Double D d e)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem entry_mul (x y : Matrix Z Z K) (i j : X ⊕ Y) :
    (x*y) (a.key i) (a.key j) =
    (x.submatrix a.key a.key * y.submatrix a.key a.key) i j := by
  exact (a.key.sum_comp (fun z => x (a.key i) z * y z (a.key j))).symm

theorem commutes (x : cycles d) (y : cycles e) {z : Matrix Z Z K}
    (h : ∀ i j, z (a.key i) (a.key j) = Box.blocks x.val y.val i j) : z ∈ cycles D := by
  change D*z = z*D
  ext i j
  obtain ⟨i,rfl⟩ := a.key.surjective i
  obtain ⟨j,rfl⟩ := a.key.surjective j
  have hD : D.submatrix a.key a.key = Box.blocks d e := Matrix.ext a.entries
  have hz : z.submatrix a.key a.key = Box.blocks x.val y.val := Matrix.ext h
  rw [a.entry_mul,a.entry_mul,hD,hz,Box.blocks_mul,Box.blocks_mul,cycle x,cycle y]

end Double

end Green

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}
    (gp : IsPGroup p P) (a : Box.System G K X) (b : Box.System G K Y)

variable {M S : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K (Weyl P)) U] [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]

local notation "B" => Ambient K G M P S
local notation "I" => indSpace K P S
local notation "C" => Room K (Weyl P) U

variable (f : a.H ≃ₗ[K] M) (g : b.H ≃ₗ[K] (indSpace K P S))
    (l : Homology (lin (restriction P a.d)) ≃ₗ[K] U)
    (m : Homology (lin (restriction P b.d)) ≃ₗ[K] (Weyl P → K))

variable [Fintype G] {c : Model K P (Ambient K G M P S) (Room K (Weyl P) U)}
    (hc : Tracks gp (a.sum b).hd (a.sum b).square (world a b f g) (point gp a b l m) c)

attribute [local instance] FlagAction.action

include hc in
theorem compare_blocks (x : cycles a.d) (y : cycles b.d)
    (hx : ∀ (u : G) i j, x.val (u • i) (u • j) = x.val i j)
    (hy : ∀ (u : G) i j, y.val (u • i) (u • j) = y.val i j)
    (x' : cycles (restriction P a.d)) (y' : cycles (restriction P b.d))
    (hx' : x'.val = restriction P x.val) (hy' : y'.val = restriction P y.val)
    (u : invariantRing G (End K B))
    (hu : ∀ v, look (u.val v) =
      (read a.square f x (look v).1, read b.square g y (look v).2)) (v : C) :
    view ((c.realize (localize P u)).val v) =
      (read (restricted_square gp a.hd a.square) l x' (view v).1,
       read (restricted_square gp b.hd b.square) m y' (view v).2) := by
  let z : cycles (a.sum b).d := blockCycle x y
  have hi : z.val ∈ invariantRing P (Matrix (X ⊕ Y) (X ⊕ Y) K) := by
    intro s
    apply fixes (d := z.val)
    rintro w (i|i) (j|j)
    · exact hx w _ _
    · rfl
    · rfl
    · exact hy w _ _
  have he : (restrict P u).val = read (a.sum b).square (world a b f g) z := by
    apply LinearMap.ext
    intro t
    apply look.injective
    change look (u.val t) = _
    rw [hu,world_change]
    exact ((big a b).read_pair f g x y z (fun _ _ => rfl) _).symm
  have hd : ∀ i j, restriction P z.val ((small gp a b).key i) ((small gp a b).key j) =
      Box.blocks x'.val y'.val i j := by
    rw [hx',hy']
    exact Box.pieces_entries P _ _
  let z' : cycles (restriction P (a.sum b).d) :=
    ⟨_,(small gp a b).commutes x' y' hd⟩
  change view (c.iso (br P (restrict P u)) v) = _
  rw [hc z hi _ he z' rfl,point_change]
  exact (small gp a b).read_pair l m x' y' z' hd _

end Green

end LieVertices

end
end CommutingLifts
