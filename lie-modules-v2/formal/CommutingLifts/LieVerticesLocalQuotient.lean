module
public import CommutingLifts.LieVerticesLocalTransfer

/-!
# Fixed coordinates are precisely the quotient by the relative traces from proper subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module
namespace LocalBasis.Term

variable {T X K : Type} [Group T] [MulAction T X] [Field K]
attribute [local instance] reindexing


variable [Fintype T] [Fintype X]

theorem reconstruct (v : inv T X K) (hv : readFixed T X K v = 0) :
    v.val ∈ traces T X K := by
  let w (i : X) : X → K := Pi.single i (v.val i)
  have hf : Family T w := by
    intro a i
    funext j
    change (Pi.single (a • i) (v.val (a • i)) : X → K) j = (Pi.single i (v.val i) : X → K) (a⁻¹ • j)
    simp only [Pi.single_apply,v.property a i,inv_smul_eq_iff]
  have hw (i : X) : ∑ x : orbit T i, w x.val ∈ traces T X K := by
    obtain ⟨y,_,hy⟩ := hf.orbit_transfer i
    rcases (le_top : stabilizer T i ≤ ⊤).eq_or_lt with h|h
    · have hi : i ∈ fixedPoints T X := fun a => mem_stabilizer_iff.mp
        (show a ∈ stabilizer T i by rw [h]; exact Subgroup.mem_top a)
      have e : v.val i = 0 := congrFun hv ⟨i,hi⟩
      have hz : ∑ x : orbit T i, w x.val = 0 := by
        apply sum_eq_zero
        intro x _
        obtain ⟨a,ha⟩ := mem_orbit_iff.mp x.property
        rw [← ha,hi a]
        simp [w,e]
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨_,h,y,hy⟩
  let Ω := orbitRel.Quotient T X
  let : Fintype Ω := Fintype.ofFinite _
  have he : v.val = ∑ i, w i := by
    funext i
    simp [w,Finset.sum_apply,Pi.single_apply]
  rw [he,← (selfEquivSigmaOrbits' T X).symm.sum_comp w,Fintype.sum_sigma]
  apply Submodule.sum_mem
  intro o _
  have eq := orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'
  change ∑ x : o.orbit, w x.val ∈ traces T X K
  rw [← (Set.equivOfEq eq.symm).sum_comp (fun z => w z.val)]
  exact hw o.out

variable {p : ℕ} [Fact p.Prime] [CharP K p]

def denominator (T X K : Type) [Group T] [MulAction T X] [Field K] [Fintype T] :
    Submodule K (inv T X K) := (traces T X K).comap (inv T X K).subtype

theorem kernel (hp : IsPGroup p T) :
    denominator T X K = LinearMap.ker (readFixed T X K) := by
  ext v
  rw [LinearMap.mem_ker]
  exact ⟨fun hv => funext fun i => kills hp i (v := v.val) hv,reconstruct v⟩

abbrev Quot (T X K : Type) [Group T] [MulAction T X] [Field K] [Fintype T] :=
  (inv T X K) ⧸ denominator T X K

def fixedIso (hp : IsPGroup p T) : Quot T X K ≃ₗ[K] (fixedPoints T X → K) :=
  (Submodule.quotEquivOfEq _ _ (kernel hp)).trans
    (LinearMap.quotKerEquivOfSurjective _ onto)

theorem on_mk (hp : IsPGroup p T) (v : inv T X K) :
    fixedIso (K := K) (X := X) hp ((denominator T X K).mkQ v) = readFixed T X K v := rfl

end LocalBasis.Term

end LieVertices

end
end CommutingLifts
