module
public import CommutingLifts.LieVerticesTransposeMatching
public import CommutingLifts.LieVerticesRelabel

/-!
# A transpose of a norm homotopy detects norm zero on the dual complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Matrix MulAction
namespace FlagAction
variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
  {d : Matrix X X K} (σ : G →* Equiv.Perm X)
  (hσ : ∀ g i j, d (σ g i) (σ g j) = d i j) (sq : d*d = 0)

variable [Fintype G]

theorem vanishing :
    (∑ g : G, rho σ hσ sq g) = 0 ↔
      ∃ h : Matrix X X K, d*h+h*d = ∑ g : G, perm K (σ g) := by
  let E := actHom sq (LinearEquiv.refl K _)
  let a := ∑ g : G, morphism σ hσ g
  have eq : (∑ g : G, rho σ hσ sq g) = E (Ideal.Quotient.mk (nulls d) a) :=
    (map_sum (read sq (LinearEquiv.refl K _)) _ _).symm
  rw [eq,map_eq_zero_iff E E.injective,Ideal.Quotient.eq_zero_iff_mem]
  change (∃ h : Matrix X X K, d*h+h*d = a.val) ↔ _
  have av : a.val = ∑ g : G, perm K (σ g) :=
    map_sum (cycles d).subtype (fun g => morphism σ hσ g) univ
  rw [av]

omit [Fintype X] in
theorem sum_transpose :
    (∑ g : G, perm K (σ g))ᵀ = ∑ g : G, perm K (σ g) := by
  rw [transpose_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.inv G) (fun g => perm K (σ g)))
  apply sum_congr rfl
  intro g _
  change (perm K (σ g))ᵀ = perm K (σ g⁻¹)
  rw [map_inv]
  ext i j
  simp only [transpose_apply,perm,of_apply]
  have h : i = (σ g)⁻¹ j ↔ j = (σ g) i :=
    (σ g).eq_symm_apply.trans eq_comm
  simp only [h]

theorem reversed (h : (∑ g : G, rho σ hσ sq g) = 0) :
    (∑ g : G, rho (d := dᵀ) σ (fun g i j => hσ g j i)
      (Morse.Matching.transpose_sq sq) g) = 0 := by
  obtain ⟨v,hv⟩ := (vanishing σ hσ sq).mp h
  apply (vanishing _ _ _).mpr
  refine ⟨vᵀ,?_⟩
  rw [← sum_transpose σ,← hv,transpose_add,transpose_mul,transpose_mul,add_comm]

end FlagAction

end LieVertices

end
end CommutingLifts
