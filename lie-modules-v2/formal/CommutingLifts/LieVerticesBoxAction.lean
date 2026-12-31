module
public import CommutingLifts.LieVerticesBoxSystem
public import CommutingLifts.LieVerticesBoxKunneth
public import CommutingLifts.LieVerticesComplexIso
public import CommutingLifts.LieVerticesWeylAction

/-!
# The action on cycle classes and mixed Brauer comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Box.System
variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
  [Fintype X] [Fintype Y] (a : System G K X) (b : System G K Y)
  [DecidableEq X] [DecidableEq Y]

abbrev H := Homology (lin a.d)

abbrev rep := outer a.hd a.square

abbrev space := a.rep.asModule

def rotate (g : G) := Move.forward K (toPerm g : Equiv.Perm X)

theorem closes (g : G) (v : X → K) (hv : lin a.d v = 0) :
    lin a.d (rotate (K := K) g v) = 0 :=
  (Move.intertwine (toPerm g) (a.hd g) v).trans
    ((congrArg (rotate (K := K) g) hv).trans (map_zero _))

theorem move (r : Retraction (lin a.d)) (g : G) (v : X → K) (hv : lin a.d v = 0) :
    a.rep g (r.π v) = r.π (rotate (K := K) g v) := by
  let x : LinearMap.ker (lin a.d) := ⟨v,hv⟩
  let y : LinearMap.ker (lin a.d) := ⟨_,a.closes g v hv⟩
  refine (Move.rho_eq (toPermHom G X) a.hd a.square g _).trans ?_
  change Move.hom (toPerm g) (a.hd g) (r.π x.val) = r.π y.val
  rw [r.descends,r.descends]
  exact Move.transport _ _ x y (fun i => Move.at_image _ v i)

theorem at_bot {n : ℤ} (c : a.At ⊥ n) : Concentrated a.w a.d n := by
  let f : fixedPoints (⊥ : Subgroup G) X ≃ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,fun g => by
        have he : g.val = 1 := g.property
        change g.val • x = x
        rw [he,one_smul]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact relabel f (fun _ _ => rfl) (fun _ => rfl) c

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G} (gp : IsPGroup p P)

theorem comparison (h : ∀ Q ≤ P, ∃ n, a.At Q n) :
    Nonempty (Model K P a.space (inner gp a.hd a.square).asModule) :=
  homology_model gp a.hd a.square (fun g => a.hw g.val) a.step h

theorem mixed (h : ∀ Q ≤ P, ∃ n, a.At Q n ∧ b.At Q n) :
    Nonempty (Model K P (a.sum b).space
      (inner gp (a.sum b).hd (a.sum b).square).asModule) := by
  apply comparison
  intro Q hQ
  obtain ⟨n,h₁,h₂⟩ := h Q hQ
  exact ⟨n,a.at_sum b (gp.to_le hQ) h₁ h₂⟩

end Box.System

end LieVertices

end
end CommutingLifts
