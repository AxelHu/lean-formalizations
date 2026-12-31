module

public import CommutingLifts.LieVerticesBooleanSignPermutation

/-!
# Relabelling by the Boolean order action and the induced cohomology map
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry
open Flags.Boolean (translation)

variable {X : Type} [Fintype X] [DecidableEq X] (K : Type) [Field K]

theorem byIso (σ : Perm X) (v : Coh X K) :
    Send.byIso K (translation σ) (translation σ).map_bot (translation σ).map_top v =
      (Perm.sign σ : ℤ) • v := by
  refine (outer_eq (D := Set X) K σ v).symm.trans ?_
  exact LinearMap.congr_fun (permutation K σ) v

/-- The same formula for the interval transport given by its order embedding. -/
theorem pass (σ : Perm X) :
    (Send.pass K (translation (X := X) σ).toOrderEmbedding (translation σ).map_bot
      (translation σ).map_top (fun y _ _ => (translation σ).surjective y)).toLinearMap =
        (Perm.sign σ : ℤ) • LinearMap.id :=
  LinearMap.ext (byIso K σ)

variable {G : Type} [Group G] [MulAction G X]

/-- Only the permutation induced on the underlying finite set enters. -/
theorem natural (g : G) :
    outerAction G X K g = (Perm.sign (toPerm g : Perm X) : ℤ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact (outer_eq (D := Set X) K g v).trans (byIso K (toPerm g) v)

/-- Transport on the actual complex by the permutation of full flags. -/
theorem hom (g : G) :
    (Move.hom (d := mat (Set X) K) (e := mat (Set X) K)
      (toPerm g) (matrix (G := G) K g)).toLinearMap =
      (Perm.sign (toPerm g : Perm X) : ℤ) • LinearMap.id := by
  let t : Set X ≃o Set X := translation g
  have he := equal_hom (d := mat (Set X) K) (e := mat (Set X) K)
    (toPerm g) (Send.iso t.toOrderEmbedding t.map_bot t.map_top (fun y _ _ => t.surjective y))
    (matrix (G := G) K g) (Send.differential t.toOrderEmbedding t.map_bot t.map_top K)
    (fun _ => rfl)
  rw [he]
  exact pass K (toPerm g : Perm X)

end
end CommutingLifts.LieVertices.BooleanSign
