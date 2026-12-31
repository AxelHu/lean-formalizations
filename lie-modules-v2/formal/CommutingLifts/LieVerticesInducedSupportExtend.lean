module

public import CommutingLifts.LieVerticesInducedSupportRestrict

/-!
# Extension by zero and the support projection
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

variable {K G : Type} [Field K] [Group G] {H N : Subgroup G}
    {W : Type} [AddCommGroup W] [Module K W]
    (h : H ≤ N) (ρ : Representation K H W)

def extendValue (f : inside h ρ) (g : G) : ρ.asModule :=
  if hg : g ∈ N then (pullEquiv h ρ).symm (f.val ⟨g, hg⟩) else 0

theorem extendValue_in (f : inside h ρ) (x : N) :
    extendValue h ρ f x.val = (pullEquiv h ρ).symm (f.val x) :=
  dite_eq_left x.property

theorem extendValue_out (f : inside h ρ) {g : G} (hg : g ∉ N) :
    extendValue h ρ f g = 0 := dite_eq_right hg

theorem extendValue_mul (f : inside h ρ) (g : G) (p : H) :
    extendValue h ρ f (g * p.val) = MonoidAlgebra.of K H p⁻¹ • extendValue h ρ f g := by
  by_cases hg : g ∈ N
  · let x : N := ⟨g, hg⟩
    let q := (Subgroup.subgroupOfEquivOfLe h).symm p
    change extendValue h ρ f (x * q.val).val =
      MonoidAlgebra.of K H p⁻¹ • extendValue h ρ f x.val
    rw [extendValue_in h ρ f (x * q.val), extendValue_in h ρ f x, f.property]
    exact pullEquiv_symm_act h ρ p⁻¹ (f.val x)
  · have hm := mt (N.mul_mem_cancel_right (h p.property)).mp hg
    rw [extendValue_out h ρ f hm, extendValue_out h ρ f hg, smul_zero]

/-- Extend an induced function on N by zero off N. -/
def extendN : inside h ρ →ₗ[K] indSpace K H ρ.asModule where
  toFun f := ⟨extendValue h ρ f, extendValue_mul h ρ f⟩
  map_add' f f' := by
    apply Subtype.ext
    funext g
    change extendValue h ρ (f + f') g = extendValue h ρ f g + extendValue h ρ f' g
    by_cases hg : g ∈ N
    · let x : N := ⟨g, hg⟩
      rw [extendValue_in h ρ (f + f') x, extendValue_in h ρ f x, extendValue_in h ρ f' x]
      exact map_add (pullEquiv h ρ).symm _ _
    · simp only [extendValue_out h ρ _ hg, add_zero]
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change extendValue h ρ (c • f) g = c • extendValue h ρ f g
    by_cases hg : g ∈ N
    · rw [extendValue_in h ρ (c • f) ⟨g, hg⟩, extendValue_in h ρ f ⟨g, hg⟩]
      exact map_smul (pullEquiv h ρ).symm _ _
    · rw [extendValue_out h ρ _ hg, extendValue_out h ρ _ hg, smul_zero]

theorem extendN_shift (z : N) (f : inside h ρ) :
    extendN h ρ (shift z f) = shift z.val (extendN h ρ f) := by
  apply Subtype.ext
  funext g
  change extendValue h ρ (shift z f) g = extendValue h ρ f (z.val⁻¹ * g)
  by_cases hg : g ∈ N
  · let x : N := ⟨g, hg⟩
    change extendValue h ρ (shift z f) x.val = extendValue h ρ f (z⁻¹ * x).val
    rw [extendValue_in h ρ _ x, extendValue_in h ρ f (z⁻¹ * x)]
    rfl
  · have hm := mt (N.mul_mem_cancel_left (N.inv_mem z.property)).mp hg
    rw [extendValue_out h ρ _ hg, extendValue_out h ρ _ hm]

theorem restrict_extend (f : inside h ρ) : restrictN h ρ (extendN h ρ f) = f := by
  apply Subtype.ext
  funext x
  change pullEquiv h ρ (extendValue h ρ f x.val) = f.val x
  rw [extendValue_in, LinearEquiv.apply_symm_apply]

theorem extend_restrict (F : indSpace K H ρ.asModule) :
    extendN h ρ (restrictN h ρ F) = cut K ρ.asModule h F := by
  apply Subtype.ext
  funext g
  change extendValue h ρ (restrictN h ρ F) g = if g ∈ N then F.val g else 0
  by_cases hg : g ∈ N
  · rw [extendValue_in h ρ _ ⟨g, hg⟩, restrictN_apply, LinearEquiv.symm_apply_apply, ite_eq_left hg]
  · rw [extendValue_out h ρ _ hg, ite_eq_right hg]

end
end CommutingLifts.LieVertices.InducedCorner
