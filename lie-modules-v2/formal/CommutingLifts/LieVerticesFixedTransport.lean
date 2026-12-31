module
public import CommutingLifts.LieVerticesLocalDiagram
public import CommutingLifts.LieVerticesLatticeModels

/-!
# Transport from a concrete model of the invariant lattice to fixed coflags
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction FlagAction
namespace Flags.Symmetry
open Actual

variable {D G B : Type} [Group G] [Lattice D] [BoundedOrder D] [Symmetry G D]
    [Lattice B] [BoundedOrder B] {P : Subgroup G} (e : B ≃o (stable P D))

def embedding : B ↪o D :=
  e.toOrderEmbedding.trans (forget P D)

theorem lower : embedding e ⊥ = ⊥ := congrArg (forget P D) e.map_bot

theorem upper : embedding e ⊤ = ⊤ := congrArg (forget P D) e.map_top

def lift : Full B ≃ fixedPoints P (Full D) :=
  (Send.iso e.toOrderEmbedding e.map_bot e.map_top
    (fun y _ _ => e.surjective y)).trans (fixed P D)

theorem val (x : Full B) :
    (lift e x).val = Send.send (embedding e) (lower e) (upper e) x := by
  apply Subtype.ext
  change (x.val.map _).map _ = _
  rw [map_map]
  rfl

variable (K : Type) [Field K]

theorem lift_mat (x y : Full B) :
    restriction P (mat D K) (lift e x) (lift e y) = mat B K x y := by
  change mat D K (lift e x).val (lift e y).val = _
  rw [val,val]
  exact Send.differential (embedding e) (lower e) (upper e) K x y

theorem lifted (g : NormGroup P) (a : B ≃o B)
    (comm : ∀ i, relabel g.val (embedding e i) = embedding e (a i)) (x : Full B) :
    weylHom P (Full D) (toWeyl P g) (lift e x) =
      lift e (Send.send a.toOrderEmbedding a.map_bot a.map_top x) := by
  apply Subtype.ext
  change g.val • (lift e x).val = (lift e _).val
  rw [val,val]
  exact Send.commuting (embedding e) (lower e) (upper e) (embedding e) (lower e)
    (upper e) a a.map_bot a.map_top (relabel g.val)
    (relabel g.val).map_bot (relabel g.val).map_top comm x

variable [Fintype B] [Fintype D] {p : ℕ} [Fact p.Prime] [CharP K p]

def transfer :
    Cut.H K (⊥ : B) ⊤ ≃ₗ[K] Homology (lin (restriction P (mat D K))) :=
  Move.hom (d := mat B K) (e := restriction P (mat D K)) (lift e) (lift_mat e K)

set_option maxHeartbeats 600000 in
theorem transfer_action (grp : IsPGroup p P) (g : NormGroup P) (a : B ≃o B)
    (comm : ∀ i, relabel g.val (embedding e i) = embedding e (a i)) (v : Cut.H K (⊥ : B) ⊤) :
    inner grp (d := mat D K) (matrix (G := G) K) (square K _ _) (toWeyl P g)
        (transfer e K v) =
      transfer e K (Send.byIso K a a.map_bot a.map_top v) :=
  traverse (d := restriction P (mat D K)) (weylHom P _) (weyl_entries (matrix (G := G) K))
    (restricted_square grp (matrix (G := G) K) (square K _ _))
    (lift e) (lift_mat e K) (toWeyl P g) a a.map_bot a.map_top (lifted e g a comm) v

end Flags.Symmetry

end LieVertices

end
end CommutingLifts
