module
public import CommutingLifts.LieVerticesGreenDoubleIso

/-!
# Read a block operator on the two homologies independently.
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

variable {M N T : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup T] [Module K T]

theorem read_class (sq : d*d = 0) (f : Homology (lin d) ≃ₗ[K] M)
    (x : cycles d) {v : X → K} (h : lin d v = 0) :
    read sq f x (f ((retractAt sq).π v)) = f ((retractAt sq).π (lin x.val v)) := by
  let y : LinearMap.ker (lin d) := ⟨v,h⟩
  let z : LinearMap.ker (lin d) := ⟨lin x.val v,preserves x y⟩
  rw [show v = y.val from rfl]
  change _ = f ((retractAt sq).π z.val)
  rw [(retractAt sq).descends y,(retractAt sq).descends z,read_mk]

theorem read_change (sq : d*d = 0) (f : Homology (lin d) ≃ₗ[K] M)
    (g : M ≃ₗ[K] N) (x : cycles d) (v : M) :
    read sq (f.trans g) x (g v) = g (read sq f x v) := by
  obtain ⟨y,rfl⟩ := f.surjective v
  obtain ⟨z,rfl⟩ := (boundaries (lin d)).mkQ_surjective y
  change read sq (f.trans g) x (f.trans g _) = _
  rw [read_mk,read_mk]
  rfl

namespace Double

variable (a : Double D d e)

local notation "H₀" => Homology (lin D)
local notation "H₁" => Homology (lin d)
local notation "H₂" => Homology (lin e)

local notation "r" => retractAt a.sq
local notation "s" => retractAt a.first
local notation "t" => retractAt a.second

def pair (f : H₁ ≃ₗ[K] M) (g : H₂ ≃ₗ[K] N) : H₀ ≃ₗ[K] M × N :=
  a.iso.trans (LinearEquiv.prodCongr f g)

theorem pair_mk (f : H₁ ≃ₗ[K] M) (g : H₂ ≃ₗ[K] N) {v : Z → K} (h : lin D v = 0) :
    a.pair f g ((r).π v) = (f ((s).π (a.split v).1),g ((t).π (a.split v).2)) := by
  rw [pair,LinearEquiv.trans_apply,a.iso_apply h]
  rfl

theorem read_pair (f : H₁ ≃ₗ[K] M) (g : H₂ ≃ₗ[K] N)
    (x : cycles d) (y : cycles e) (z : cycles D)
    (h : ∀ i j, z.val (a.key i) (a.key j) = Box.blocks x.val y.val i j)
    (v : M × N) :
    read a.sq (a.pair f g) z v = (read a.first f x v.1,read a.second g y v.2) := by
  obtain ⟨u,rfl⟩ := (a.pair f g).surjective v
  let w := (r).ι u
  have h₀ : lin D w = 0 := (r).closed u
  have hz : lin D (lin z.val w) = 0 := preserves z ⟨w,h₀⟩
  obtain ⟨hd,he⟩ := a.closed.mp h₀
  rw [← (r).retract u]
  change read _ _ _ (a.pair f g ((r).π w)) =
    (read _ _ _ (a.pair f g ((r).π w)).1,read _ _ _ (a.pair f g ((r).π w)).2)
  rw [read_class _ _ _ h₀,a.pair_mk f g hz,a.pair_mk f g h₀,a.diagonal h]
  exact Prod.ext (read_class _ _ _ hd).symm (read_class _ _ _ he).symm

end Double
end Green

end LieVertices

end
end CommutingLifts
