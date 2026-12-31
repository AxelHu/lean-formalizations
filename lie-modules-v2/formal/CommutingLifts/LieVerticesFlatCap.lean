module
public import CommutingLifts.LieVerticesFlatResidual
public import CommutingLifts.LieVerticesLineCriterion

/-!
# The dual of the affine source is absolutely indecomposable of full vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction
namespace Flags.Flat.Shift
variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
    (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

variable [Finite V] (K : Type) [Field K]

theorem base [Subsingleton V] : finrank K (coflags (ZMod p) V K) = 1 := by
  have sh : Short (⊥ : AffineSubspace (ZMod p) V) ⊤ := by
    intro A _ _
    rcases A.eq_bot_or_nonempty with h|⟨x,hx⟩
    · exact Or.inl h
    · right
      exact top_unique fun y _ => by rw [Subsingleton.elim y x]; exact hx
  have ne : (⊥ : AffineSubspace (ZMod p) V) ≠ ⊤ := bot_ne_top
  exact (sh.rule.coordinates K (sh.one ne)).finrank_eq.trans
    ((finrank_pi _).trans (sh.count bot_le))

omit [Finite V] in
theorem flat_point (h : Function.Surjective s.move) :
    Subsingleton (V ⧸ s.span (ZMod p) ⊤) := by
  have hz (x : V ⧸ s.span (ZMod p) ⊤) : x = 0 := by
    obtain ⟨v,rfl⟩ := (s.span (ZMod p) ⊤).mkQ_surjective x
    obtain ⟨g,rfl⟩ := h v
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact s.part (ZMod p) ⊤ ⟨g,Subgroup.mem_top g⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable [Fintype G] [CharP K p] (grp : IsPGroup p G) (h : Function.Bijective s.move)

omit [Fintype G] in
include h in
theorem at_all :
    finrank K (s.localRep (ZMod p) K (grp.to_subgroup ⊤)).asModule = 1 := by
  let := s.flat_point (p := p) h.2
  exact (s.localRep (ZMod p) K (grp.to_subgroup ⊤)).asModuleEquiv.finrank_eq.trans
    ((s.read (ZMod p) ⊤ K).symm.finrank_eq.trans (base _))

include grp h in
theorem full_vertex (e : invariantRing G (End K (s.rho (ZMod p) K).asModule))
    (he : Primitive e) : AtVertex ⊤ e := by
  let : FiniteDimensional K (s.rho (ZMod p) K).asModule :=
    Module.Finite.of_injective (s.rho (ZMod p) K).asModuleEquiv.toLinearMap
      (s.rho (ZMod p) K).asModuleEquiv.injective
  let : StablePowers (End K (s.rho (ZMod p) K).asModule) := StablePowers.finite_dimension K _
  obtain ⟨Q,hq⟩ := Small.exists_vertex he
  by_cases eq : Q = ⊤
  · exact eq ▸ hq
  let : Fintype (Weyl Q) := Fintype.ofFinite _
  obtain ⟨c⟩ := s.model (ZMod p) K (grp.to_subgroup Q)
  exact (Cap.excludes grp (s.localRep (ZMod p) K (grp.to_subgroup Q))
    c (s.local_null (grp.to_subgroup Q) h eq K) he.idem hq).elim

include grp h in
theorem dual_source :
    Indecomposable (MonoidAlgebra K G) (s.rho (ZMod p) K).asModule ∧
      Vertex K (⊤ : Subgroup G) (s.rho (ZMod p) K).asModule := by
  let : FiniteDimensional K (s.rho (ZMod p) K).asModule :=
    Module.Finite.of_injective (s.rho (ZMod p) K).asModuleEquiv.toLinearMap
      (s.rho (ZMod p) K).asModuleEquiv.injective
  obtain ⟨c⟩ := s.model (ZMod p) K (grp.to_subgroup ⊤)
  exact Cap.single c (s.at_all K grp h) (s.full_vertex K grp h)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
