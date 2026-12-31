module
public import CommutingLifts.LieVerticesBundleSingle

/-!
# A single vertex for induction from a complex with zero norms at proper subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G} [Field K] [Fintype G]
    [Fintype X] [MulAction P X] (a : Box.System P K X) [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [CharP K p] (grp : IsPGroup p G)

variable (localAt : ∀ V : Subgroup G, ∃ n, (induced a).At V n)

omit [Fintype G] [Field K] [Fintype X] [MulAction P X] [DecidableEq X] [Fact p.Prime] [CharP K p] in
theorem full (i : fixedPoints V (G ⧸ P)) (hi : seen i = ⊤) (g : G) :
    g ∈ V ↔ (rep i.val)⁻¹ * g * rep i.val ∈ P := by
  constructor
  · intro hg
    rw [mul_assoc]
    have e := change_val i ⟨g,hg⟩
    exact e ▸ (change i ⟨g,hg⟩).property
  · intro hg
    let h : P := ⟨_,hg⟩
    have he := (back_mem i h).mpr (show h ∈ seen i by rw [hi]; exact Subgroup.mem_top _)
    change rep i.val * ((rep i.val)⁻¹ * g * rep i.val) * (rep i.val)⁻¹ ∈ V at he
    rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at he

include grp localAt in
theorem vertices
    (hz : ∀ (V : Subgroup P) [Fintype (Weyl V)], V ≠ ⊤ →
      (∑ g : Weyl V, inner (grp.to_subgroup P |>.to_subgroup V) a.hd a.square g) = 0)
    [StablePowers (End K (induced a).space)]
    (e : invariantRing G (End K (induced a).space)) (he : Primitive e) :
    AtVertex P e := by
  obtain ⟨V,hv⟩ := Small.exists_vertex he
  by_cases h : ∃ i : fixedPoints V (G ⧸ P), seen i = ⊤
  · obtain ⟨i,hi⟩ := h
    exact Small.vertex_conjugate (rep i.val) (full i hi) he hv
  push Not at h
  let : Fintype (Weyl V) := Fintype.ofFinite _
  have gv := grp.to_subgroup V
  obtain ⟨c⟩ := (induced a).comparison gv (fun Q _ => localAt Q)
  have hzero := local_vanish a gv (by
    intro i _
    exact hz (seen i) (h i))
  exact (Cap.excludes grp _ c hzero he.idem hv).elim

include grp localAt in
theorem single
    (hz : ∀ (V : Subgroup P) [Fintype (Weyl V)], V ≠ ⊤ →
      (∑ g : Weyl V, inner (grp.to_subgroup P |>.to_subgroup V) a.hd a.square g) = 0)
    (rank : finrank K (localH a P) = Nat.card (Weyl P)) :
    Indecomposable (MonoidAlgebra K G) (induced a).space ∧
    Vertex K P (induced a).space := by
  let ρ := inner (grp.to_subgroup P) (induced a).hd (induced a).square
  let : FiniteDimensional K ρ.asModule :=
    Module.Finite.of_injective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
  let : FiniteDimensional K (induced a).space := Module.Finite.of_injective
    (induced a).rep.asModuleEquiv.toLinearMap (induced a).rep.asModuleEquiv.injective
  let : StablePowers (End K (induced a).space) := StablePowers.finite_dimension K _
  obtain ⟨c⟩ := (induced a).comparison (grp.to_subgroup P) (fun Q _ => localAt Q)
  exact Cap.single_at grp c (ρ.asModuleEquiv.finrank_eq.trans rank)
    (vertices a grp localAt hz)

end Bundle

end LieVertices

end
end CommutingLifts
