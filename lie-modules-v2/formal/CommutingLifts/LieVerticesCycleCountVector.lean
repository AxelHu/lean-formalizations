module

public import CommutingLifts.LieVerticesCycleCountAdmissible
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# One primitive eigenvector per admissible orbit
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]
    {ρ : Representation K (Sn n) N} (bK : Monomial ρ X) {ξ : K}

def twisted (ρ : Representation K (Sn n) N) (ξ : K) : End K N := ξ⁻¹ • ρ Cyc

/-- The geometric series stops after a single trip around the orbit. -/
def vector (ξ : K) (o : Orbit n X) : N :=
  (∑ i ∈ range (len o), (twisted ρ ξ)^i) (bK.basis o.out)

theorem twisted_return (hξ : ξ ≠ 0) (o : Orbit n X) (ha : (weight bK o : K) = ξ^len o) :
    (twisted ρ ξ ^ len o) (bK.basis o.out) = bK.basis o.out := by
  rw [twisted,smul_pow,← map_pow,LinearMap.smul_apply,
    return_action bK o _ (orbit_out _),ha,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hξ)]

theorem vector_eigen (hξ : ξ ≠ 0) (o : Orbit n X) (ha : (weight bK o : K) = ξ^len o) :
    vector bK ξ o ∈ End.eigenspace (ρ Cyc) ξ := by
  have h := DFunLike.congr_fun (mul_geom_sum (twisted ρ ξ) (len o)) (bK.basis o.out)
  rw [mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.sub_apply,
    one_apply_eq_self,one_apply_eq_self,twisted_return bK hξ o ha,sub_self,sub_eq_zero] at h
  change twisted ρ ξ (vector bK ξ o) = vector bK ξ o at h
  rw [twisted,LinearMap.smul_apply] at h
  rw [End.mem_eigenspace_iff]
  exact (inv_smul_eq_iff₀ hξ).mp h

variable [Fintype X]

theorem vector_coord (ξ : K) (o : Orbit n X) (x : X) :
    bK.basis.equivFun (vector bK ξ o) x =
      ∑ i ∈ range (len o), if Cyc^i • o.out = x then
        (ξ⁻¹)^i * (bK.c (Cyc^i) o.out : K) else 0 := by
  rw [vector,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [twisted,smul_pow,← map_pow,LinearMap.smul_apply,bK.move,map_smul,map_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Basis.equivFun_self]
  split <;> simp

theorem vector_own (hn : 1 ≤ n) (ξ : K) (o : Orbit n X) :
    bK.basis.equivFun (vector bK ξ o) o.out = 1 := by
  rw [vector_coord,sum_eq_single_of_mem 0 (mem_range.mpr (len_pos hn o))]
  · simp [bK.c_one]
  intro i hi hi₀
  exact ite_eq_right (minimal o (by omega) (mem_range.mp hi))

theorem vector_other (ξ : K) (o : Orbit n X) {x : X} (h : orbitOf n x ≠ o) :
    bK.basis.equivFun (vector bK ξ o) x = 0 := by
  rw [vector_coord]
  apply sum_eq_zero
  intro i _
  exact ite_eq_right fun he => h ((orbit_eq.mpr ⟨i,he⟩).trans (orbit_out o))

end
end CommutingLifts.LieVertices.CycleCount
