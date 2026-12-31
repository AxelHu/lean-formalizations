module
public import CommutingLifts.LieVerticesImageNorm
public import CommutingLifts.LieVerticesWeylModel
public import CommutingLifts.LieVerticesSmallPositiveFlags

/-!
# The Weyl subgroup fixing the orbit set supports a relative trace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction Dynkin
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

open Beyond

omit [Fact p.Prime] in
theorem no_larger (a : Letter n) (U : Subgroup (Weyl P))
    (triv : U ≤ (onSlots P).ker) (ne : U ≠ ⊥) :
    ¬Supported (pre U) (Letter n) p := by
  intro hs
  apply (Beyond.above U ne).not_ge
  intro g hg
  obtain ⟨u,hu,rfl⟩ := hg
  have he : onSlots P (toWeyl P u) = 1 := triv hu
  have eq : label P (u.val • a) = label P a := by
    rw [← on_label,← slots_mk,he,Equiv.Perm.one_apply]
  obtain ⟨r,hr⟩ := mem_orbit_iff.mp (orbitRel_apply.mp ((label_iff _ _).mp eq))
  let v : pre U := ⟨r.val,base U r.property⟩
  let w : pre U := ⟨u.val,up U u hu⟩
  have hv : v = w := Grid.free hs (x := a) hr
  change u.val ∈ P
  exact (show r.val = u.val from congrArg Subtype.val hv) ▸ r.property

variable [Fintype (Weyl P)]

include grp in
theorem transfer_kernel (hn : 1 ≤ n) (U : Subgroup (Weyl P))
    (triv : U ≤ (onSlots P).ker) (hu : IsPGroup p U) :
    NormImage U (1 : End K (localRep K grp).asModule) := by
  let a : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨c⟩ := lie_model K grp hn
  exact identity c U (fun V le h =>
    lie_zero K (pre_pgroup V grp (hu.to_le le)) hn (no_larger a V (le.trans triv) h))

include s in
theorem active_kernel (hn : 1 ≤ n) (U : Subgroup (Weyl P))
    (triv : U ≤ (onSlots P).ker) (hu : IsPGroup p U) :
    ∃ x, (∑ g : U, localRep K grp g.val x) ≠ 0 := by
  let a : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nontrivial (localRep K grp).asModule := Small.Bounds.supported_nonzero grp K s hn
  obtain ⟨c⟩ := lie_model K grp hn
  obtain ⟨v,hv⟩ := active c U hu (fun V le h =>
    lie_zero K (pre_pgroup V grp (hu.to_le le)) hn (no_larger a V (le.trans triv) h))
  let e := (localRep K grp).asModuleEquiv
  refine ⟨e v,fun hz => hv (e.injective ?_)⟩
  rw [map_sum,map_zero]
  refine Eq.trans (sum_congr rfl fun g _ => ?_) hz
  apply e.symm.injective
  change e.symm (e _) = (localRep K grp).asModuleEquiv.symm (localRep K grp g.val (e v))
  rw [e.symm_apply_apply,Representation.asModuleEquiv_symm_map_rho]
  change _ = _ • e.symm (e v)
  rw [e.symm_apply_apply]
  rfl

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
