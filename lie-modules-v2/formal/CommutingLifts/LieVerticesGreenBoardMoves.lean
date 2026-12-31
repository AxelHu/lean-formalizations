module
public import CommutingLifts.LieVerticesGreenBoard

/-!
# Track a common character globally and ordinary left translation locally.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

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

variable (χ : G → K)
    (hf : ∀ u : G, read a.square f (cyclePerm (toPerm u) (a.hd u)) = χ u • act K G M u)
    (hg : ∀ (u : G) (v : indSpace K P S),
      read b.square g (cyclePerm (toPerm u) (b.hd u)) v = χ u • shift u v)
    (hl : ∀ u : NormGroup P, read (restricted_square gp a.hd a.square) l
      (cyclePerm (localPerm _ u) (local_entries a.hd u)) = act K (Weyl P) U (toWeyl P u))
    (hm : ∀ (u : NormGroup P) (v : Weyl P → K),
      read (restricted_square gp b.hd b.square) m
        (cyclePerm (localPerm _ u) (local_entries b.hd u)) v =
          fun w => v ((toWeyl P u)⁻¹*w))

include hf hg in
theorem world_motion (u : G) :
    read (a.sum b).square (world a b f g)
      (cyclePerm (toPerm u) ((a.sum b).hd u)) = χ u • act K G B u := by
  apply LinearMap.ext
  intro v
  apply look.injective
  rw [world_change,big_move,hf,hg,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,look_move]
  rfl

include hl hm in
theorem point_motion (u : NormGroup P) :
    read (restricted_square gp (a.sum b).hd (a.sum b).square) (point gp a b l m)
      (cyclePerm (localPerm _ u) (local_entries (a.sum b).hd u)) =
        act K (Weyl P) C (toWeyl P u) := by
  apply LinearMap.ext
  intro v
  apply view.injective
  rw [point_change,small_move,hl,hm,view_move]

include hf hg hl hm in
theorem compare [Fintype G] (hχ : ∀ g, χ g ≠ 0)
    (h : ∀ Q ≤ P, ∃ n, a.At Q n ∧ b.At Q n) :
    ∃ c : Model K P B C, Tracks gp (a.sum b).hd (a.sum b).square
      (world a b f g) (point gp a b l m) c := by
  refine tracked gp (a.sum b).hd (a.sum b).square _ _ ?_ ?_
    (fun p : P => (a.sum b).hw p.val) (a.sum b).step ?_
  · exact fun u => ⟨χ u,hχ u,world_motion a b f g χ hf hg u⟩
  · exact fun u => ⟨1,one_ne_zero,by rw [one_smul]; exact point_motion gp a b l m hl hm u⟩
  · intro Q hQ
    obtain ⟨n,h₁,h₂⟩ := h Q hQ
    exact ⟨n,a.at_sum b (gp.to_le hQ) h₁ h₂⟩

end Green

end LieVertices

end
end CommutingLifts
