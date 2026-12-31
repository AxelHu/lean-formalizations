module
public import CommutingLifts.LieVerticesFlatQuotient
public import CommutingLifts.LieVerticesFixedTransport

/-!
# The local comparison and residual translations on affine cohomology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace FlagAction Differential Actual MulAction
namespace Flags.Flat.Shift
open scoped Symmetry
variable {V G : Type} [AddCommGroup V] [Group G]
  (s : Shift G V) (R : Type) [Field R] [Module R V] (P : Subgroup G)

scoped instance finiteQuotient [Finite V] (U : Submodule R V) : Finite (V ⧸ U) :=
  Finite.of_surjective U.mkQ U.mkQ_surjective

abbrev coflags (R V K : Type) [Field R] [Field K] [AddCommGroup V] [Module R V]
    [Finite V] := Cut.H K (⊥ : AffineSubspace R V) ⊤

variable [Finite V] (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

abbrev rho :=
  letI := s.symmetry R
  outer (d := Symmetry.mat (AffineSubspace R V) K)
    (Symmetry.matrix (G := G) K) (square K _ _)

abbrev localRep {P : Subgroup G} (grp : IsPGroup p P) :=
  letI := s.symmetry R
  inner grp (d := Symmetry.mat (AffineSubspace R V) K)
    (Symmetry.matrix (G := G) K) (square K _ _)

theorem fixed_degree :
    ∃ a : Rule (⊥ : s.fixed R P) ⊤,
      a.Single ((finrank R (V ⧸ s.span R P) : ℤ) + 1) := by
  let := s.symmetry R
  let e := s.quotient R P
  obtain ⟨a,ha⟩ := matching (R := R) (V := V ⧸ s.span R P)
  exact ⟨_,Send.single e.toOrderEmbedding e.map_bot e.map_top
    (fun y _ _ => e.surjective y) a ha⟩

theorem model [Fintype G] {P : Subgroup G} (grp : IsPGroup p P) :
    Nonempty (Model K P (s.rho R K).asModule (s.localRep R K grp).asModule) := by
  let := s.symmetry R
  apply Symmetry.comparison K grp
  intro Q _
  obtain ⟨a,ha⟩ := s.fixed_degree R Q
  exact ⟨a,_,ha⟩

abbrev localSpace :=
  letI := s.symmetry R
  Homology (lin (restriction P (Symmetry.mat (AffineSubspace R V) K)))

def read : coflags R (V ⧸ s.span R P) K ≃ₗ[K] s.localSpace R P K :=
  letI := s.symmetry R
  Symmetry.transfer (s.quotient R P) K

omit [Finite V] in
theorem diagram (g : G) (A : AffineSubspace R (V ⧸ s.span R P)) :
    translate R (s.move g) (s.pull R P A).val =
      (s.pull R P (translate R ((s.span R P).mkQ (s.move g)) A)).val := by
  apply AffineSubspace.ext
  intro x
  rw [mem_translate,pull_mem,pull_mem,mem_translate,map_sub]

theorem residual {P : Subgroup G} (grp : IsPGroup p P) (g : NormGroup P)
    (v : coflags R (V ⧸ s.span R P) K) :
    s.localRep R K grp (toWeyl P g) (s.read R P K v) =
      s.read R P K (Send.byIso K (shift R ((s.span R P).mkQ (s.move g.val)))
        (OrderIso.map_bot _) (OrderIso.map_top _) v) := by
  let := s.symmetry R
  exact Symmetry.transfer_action (s.quotient R P) K grp g
    (shift R ((s.span R P).mkQ (s.move g.val))) (s.diagram R P g.val) v

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
