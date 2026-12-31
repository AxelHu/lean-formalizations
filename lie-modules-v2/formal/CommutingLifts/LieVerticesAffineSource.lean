module
public import CommutingLifts.LieVerticesChainModel
public import CommutingLifts.LieVerticesFlatCap
public import CommutingLifts.LieVerticesTransposeNorm

/-!
# The actual affine homology is absolutely indecomposable, endo-permutation and of full vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction MulAction Matrix

namespace Flags.Flat.Shift
variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
    (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

open Symmetry
variable [Finite V] (K : Type) [Field K]

abbrev homology :=
  letI := s.symmetry (ZMod p)
  chains K (AffineSubspace (ZMod p) V) G

variable [CharP K p] {P : Subgroup G} (hp : IsPGroup p P)

abbrev localHomology :=
  letI := s.symmetry (ZMod p)
  fixedChains K hp (AffineSubspace (ZMod p) V)

omit [CharP K p] in
theorem same_dimension :
    finrank K (s.homology (p := p) K).asModule =
      finrank K (s.rho (ZMod p) K).asModule := by
  obtain ⟨a,ha⟩ := matching (V := V) (R := ZMod p)
  rw [(s.homology (p := p) K).asModuleEquiv.finrank_eq,
    (s.rho (ZMod p) K).asModuleEquiv.finrank_eq]
  exact (a.matching K ha).equal_rank (homogeneous K) (square K _ _)

theorem same_local :
    finrank K (s.localHomology K hp).asModule =
      finrank K (s.localRep (ZMod p) K hp).asModule := by
  let := s.symmetry (ZMod p)
  obtain ⟨a,h⟩ := s.fixed_degree (ZMod p) P
  rw [(s.localHomology K hp).asModuleEquiv.finrank_eq,
    (s.localRep (ZMod p) K hp).asModuleEquiv.finrank_eq]
  exact (restricted_matching K a h).equal_rank (fun i j => homogeneous K i.val j.val)
    (restricted_square hp (matrix (G := G) K) (square K _ _))

variable (h : Function.Bijective s.move)

include h in
theorem local_vanish [Fintype (Weyl P)] (ne : P ≠ ⊤) :
    (∑ g : Weyl P, s.localHomology K hp g) = 0 := by
  let := s.symmetry (ZMod p)
  exact reversed (d := restriction P (mat (AffineSubspace (ZMod p) V) K))
    (weylHom P _) (weyl_entries (matrix (G := G) K))
    (restricted_square hp (matrix (G := G) K) (square K _ _)) (s.local_null hp h ne K)

variable [Fintype G] (grp : IsPGroup p G)

theorem affine_model :
    Nonempty (Model K P (s.homology (p := p) K).asModule
      (s.localHomology K hp).asModule) := by
  let := s.symmetry (ZMod p)
  apply chain_model K hp
  intro Q _
  obtain ⟨a,hq⟩ := s.fixed_degree (ZMod p) Q
  exact ⟨a,_,hq⟩

include hp in
theorem affine_endo :
    EndoPermutation K P (s.homology (p := p) K).asModule := by
  let := s.symmetry (ZMod p)
  apply chain_endo K hp
  intro Q _
  obtain ⟨a,hq⟩ := s.fixed_degree (ZMod p) Q
  exact ⟨a,_,hq⟩

include grp h in
theorem affine_vertex (e : invariantRing G (End K (s.homology (p := p) K).asModule))
    (he : Primitive e) : AtVertex ⊤ e := by
  let : FiniteDimensional K (s.homology (p := p) K).asModule :=
    Module.Finite.of_injective (s.homology (p := p) K).asModuleEquiv.toLinearMap
      (s.homology (p := p) K).asModuleEquiv.injective
  let : StablePowers (End K (s.homology (p := p) K).asModule) := StablePowers.finite_dimension K _
  obtain ⟨Q,hq⟩ := Small.exists_vertex he
  by_cases eq : Q = ⊤
  · exact eq ▸ hq
  let : Fintype (Weyl Q) := Fintype.ofFinite _
  obtain ⟨c⟩ := s.affine_model K (grp.to_subgroup Q)
  exact (Cap.excludes grp (s.localHomology K (grp.to_subgroup Q))
    c (s.local_vanish K (grp.to_subgroup Q) h eq) he.idem hq).elim

include grp h in
theorem affine_cap :
    Indecomposable (MonoidAlgebra K G) (s.homology (p := p) K).asModule ∧
      Vertex K (⊤ : Subgroup G) (s.homology (p := p) K).asModule := by
  let : FiniteDimensional K (s.homology (p := p) K).asModule :=
    Module.Finite.of_injective (s.homology (p := p) K).asModuleEquiv.toLinearMap
      (s.homology (p := p) K).asModuleEquiv.injective
  obtain ⟨c⟩ := s.affine_model K (grp.to_subgroup ⊤)
  exact Cap.single c ((s.same_local K (grp.to_subgroup ⊤)).trans (s.at_all K grp h))
    (s.affine_vertex K h grp)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
