module
public import CommutingLifts.LieVerticesWeylAction

/-!
# Simultaneous comparison on all invariant chain maps with prescribed homology coordinates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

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

def Tracks (c : Model K P A Y) : Prop :=
  ∀ x : cycles d, x.val ∈ invariantRing P (Matrix X X K) →
    ∀ y : invariantRing P (End K A), y.val = read sq b x →
    ∀ z : cycles (restriction P d), z.val = restriction P x.val →
      c.iso (br P y) = read (restricted_square hp hd sq) u z

variable (he : ∀ g : G, ∃ r : K, r ≠ 0 ∧
      read sq b (cyclePerm (toPerm g) (hd g)) = r • act K G A g)
    (hu : ∀ g : NormGroup P, ∃ r : K, r ≠ 0 ∧
      read (restricted_square hp hd sq) u (cyclePerm (localPerm X g) (local_entries hd g)) =
        r • act K (Weyl P) Y (toWeyl P g))

include he hu in
theorem tracked {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i)
    (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    ∃ c : Model K P A Y, Tracks hp hd sq b u c := by
  obtain ⟨t,ht,htx⟩ := splitting (permutes P) hw hp sq step loc (fixes hd)
    (actHom sq b) (global_natural hd sq b he)
  refine ⟨⟨_,local_natural hp hd sq u hu ht⟩,?_⟩
  intro x hx y hy z hz
  let v : invariantRing P (Matrix X X K) := ⟨x.val,hx⟩
  let D : invariantRing P (Matrix X X K) := ⟨d,ht.fixedBy⟩
  have hD : D * v = v * D := Subtype.ext x.property
  let a : cycles ht.delta := ⟨br P v,by
    change br P D * br P v = br P v * br P D
    rw [← map_mul,← map_mul,hD]⟩
  have eq : ht.descend.comparison (Ideal.Quotient.mk _ a) = br P y := by
    rw [Split.comparison_mk]
    exact congrArg (br P) (Subtype.ext ((htx x).trans hy.symm))
  change localIso hp hd sq u ht (br P y) = _
  rw [← eq,localIso]
  simp only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  let F := FixedMatrix.comparison hp (permutes (X := X) (K := K) P)
  let f := onCycles F.toRingHom (show F ht.delta = restriction P d from rfl)
  have h : f a = z := Subtype.ext hz.symm
  exact congrArg (read (restricted_square hp hd sq) u) h

end FlagAction

end LieVertices

end
end CommutingLifts
