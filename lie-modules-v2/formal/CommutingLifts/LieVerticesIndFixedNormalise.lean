module

public import CommutingLifts.LieVerticesIndFixedTransfer

/-!
# The index factor and the normalised retraction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)
    (S : Subgroup G) (hs : Function.Surjective (φ.comp S.subtype))

/-- The coset formula is literally the relative trace inside the kernel. -/
theorem transfer_kernel [Fintype (φ.ker ⧸ S.subgroupOf φ.ker)] (x : small ρ φ S) :
    (transfer ρ φ S hs x).val =
      ∑ q : φ.ker ⧸ S.subgroupOf φ.ker, ρ (rep q).val x.val := by
  let _ := Fintype.ofEquiv _ (kernelCosets φ S hs)
  rw [transfer_apply,traceMap_finite,LinearMap.sum_apply]
  rw [← Equiv.sum_comp (kernelCosets φ S hs)]
  exact sum_congr rfl (fun q _ => term_mk ρ φ S hs (rep q) x)

/-- Before normalisation, inclusion followed by trace is the relative index. -/
theorem scaled (x : invariants ρ φ) :
    transfer ρ φ S hs (ins ρ φ S x) = (S.relIndex φ.ker : R) • x := by
  apply Subtype.ext
  rw [index_eq φ S hs,Subgroup.index_eq_card,Submodule.coe_smul_of_tower,transfer_apply]
  by_cases h : Finite (G ⧸ S)
  · let _ := Fintype.ofFinite (G ⧸ S)
    rw [traceMap_finite,LinearMap.sum_apply,Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul,← card_univ,← sum_const]
    exact sum_congr rfl (fun q _ => x.property (kernelRep φ S hs q))
  · let _ : Infinite (G ⧸ S) := ⟨h⟩
    simp [traceMap,h,Nat.card_eq_zero_of_infinite]

variable (hu : IsUnit (S.relIndex φ.ker : R))

def ret : small ρ φ S →ₗ[R] invariants ρ φ :=
  (↑(hu.unit⁻¹) : R) • transfer ρ φ S hs

theorem ret_move (t : T) (x : small ρ φ S) :
    ret ρ φ S hs hu (deflate (Norms.sub ρ S) (φ.comp S.subtype) hs t x) =
      deflate ρ φ hφ t (ret ρ φ S hs hu x) := by
  rw [ret,LinearMap.smul_apply,LinearMap.smul_apply,transfer_move ρ φ hφ S hs,map_smul]

@[simp] theorem ret_ins (x : invariants ρ φ) :
    ret ρ φ S hs hu (ins ρ φ S x) = x := by
  rw [ret,LinearMap.smul_apply,scaled,smul_smul,hu.val_inv_mul,one_smul]

end
end CommutingLifts.LieVertices.IndFixed
