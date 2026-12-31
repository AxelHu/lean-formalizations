module
public import CommutingLifts.LieVerticesActionFactors
public import CommutingLifts.LieVerticesLocalDiagram

/-!
# Identify invariant partition flags with the actual fixed basis equivariantly
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction FlagAction
namespace Flags.Partition
open scoped Symmetry TensorProduct
namespace Normal
variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G}

variable [Fintype X] (K : Type) [Field K] {p : ℕ}

open Symmetry Actual

abbrev localSpace (K : Type) [Field K] (P : Subgroup G) (X : Type)
    [MulAction G X] [Fintype X] :=
  Homology (lin (restriction P (mat (Setoid X) K)))

def fixedMap (P : Subgroup G) (X : Type) [MulAction G X] [Fintype X] :
    StableCoh K P X ≃ₗ[K] localSpace K P X :=
  Move.hom (d := mat (Inv P X) K) (e := restriction P (mat (Setoid X) K))
    (Symmetry.fixed P (Setoid X)) (fixed_matrix P K)

def mapFull (X : Type) [MulAction G X] (g : NormGroup P) : Full (Inv P X) ≃ Full (Inv P X) :=
  let e := Normal.stable X g
  Send.iso e.toOrderEmbedding e.map_bot e.map_top (fun y _ _ => e.surjective y)

omit [Fintype X] in
theorem commutes (g : NormGroup P) (x : Full (Inv P X)) :
    weylHom P (Full (Setoid X)) (toWeyl P g) (Symmetry.fixed P _ x) =
      Symmetry.fixed P (Setoid X) (mapFull X g x) := by
  apply Subtype.ext
  exact Send.commuting (forget P (Setoid X)) rfl rfl (forget P (Setoid X)) rfl rfl
    (Normal.stable X g) (Normal.stable X g).map_bot (Normal.stable X g).map_top
    (translate g.val) (translate g.val).map_bot (translate g.val).map_top (fun _ => rfl) x

omit [Fintype X] in
theorem entries (g : NormGroup P) (x y : Full (Inv P X)) :
    mat (Inv P X) K (mapFull X g x) (mapFull X g y) = mat (Inv P X) K x y :=
  Send.differential (Normal.stable X g).toOrderEmbedding (Normal.stable X g).map_bot
    (Normal.stable X g).map_top K x y

abbrev rhoLocal [Fact p.Prime] [CharP K p] (grp : IsPGroup p P) (X : Type)
    [MulAction G X] [Fintype X] :=
  inner grp (d := mat (Setoid X) K) (matrix (G := G) K) (square K _ _)

set_option maxHeartbeats 650000 in
theorem moved [Fact p.Prime] [CharP K p] (grp : IsPGroup p P) (g : NormGroup P)
    (v : StableCoh K P X) :
    rhoLocal K grp X (toWeyl P g) (fixedMap K P X v) =
      fixedMap K P X (Send.byIso K (Normal.stable X g) (Normal.stable X g).map_bot
        (Normal.stable X g).map_top v) := by
  let hd := matrix (D := Setoid X) (G := G) K
  exact traverse (d := restriction P (mat (Setoid X) K))
    (weylHom P _) (weyl_entries hd) (restricted_square grp hd (square K _ _))
    (Symmetry.fixed P (Setoid X)) (fixed_matrix P K)
    (toWeyl P g) (Normal.stable X g) (Normal.stable X g).map_bot
    (Normal.stable X g).map_top (commutes g) v

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
