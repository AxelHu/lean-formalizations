module

public import CommutingLifts.LieVerticesHigherCharacterBase
public import CommutingLifts.LieVerticesHigherTransport

/-!
# Transport across simultaneously identified groups and coefficient modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G H A M : Type} [CommRing R] [Group G] [Group H] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

/-- Change of coordinates on both the group and the coefficient lattice. -/
structure Relabel (ρ : Rep R G A) (σ : Rep R H M) where
  φ : G ≃* H
  e : A ≃ₗ[R] M
  move : Equivariant ρ (Model.pull φ σ) e.toLinearMap

namespace Relabel

variable {ρ : Rep R G A} {σ : Rep R H M} (b : Relabel ρ σ)

def iso (n : ℕ) : GroupH ρ n ≃ₗ[R] GroupH σ n :=
  (groupIso b.e b.move n).trans (Model.changeGroup b.φ σ n)

def law {p k : ℕ} {q : R} {U V : Series.PS} (l : Series.Law ρ p q k U V) :
    Series.Law σ p q k U V where
  f := l.f
  g := l.g
  first := l.first
  second := l.second
  profile := {
    zero := (b.iso 0).symm.trans l.profile.zero
    positive := fun n => (b.iso (n+1)).symm.trans (l.profile.positive n) }

end Relabel

/-- A coefficient tower has *only* information about successive line
extensions and changes of coordinates. No cohomology enters this datatype.
The parameter r is the starting rank (0 for untwisted, 1 for twisted). -/
inductive Tower (p r : ℕ) (base : Rep R G A) :
    ∀ {H M : Type} [Group H] [AddCommGroup M] [Module R M], Rep R H M → ℕ → Type 1
  | root : Tower p r base base 0
  | change {H M J N : Type} [Group H] [Group J] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] {ρ : Rep R H M} {σ : Rep R J N} {a : ℕ}
      (t : Tower p r base ρ a) (e : Relabel ρ σ) : Tower p r base σ a
  | extend {H M I B L : Type} [Group H] [AddCommGroup M] [Module R M]
      [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L] [Module R L]
      {ρ : Rep R H M} {χ : Option I → H →* B} {κ : Rep R (H × B) L} {a : ℕ}
      (t : Tower p r base ρ a) (e : Line.Sequence χ ρ κ) (s : B) (hs : Generates s)
      (hb : Fintype.card B = p) (hi : Fintype.card I + 1 = p^(a+r)) :
      Tower p r base κ (a+1)

end
end CommutingLifts.LieVertices.Higher
