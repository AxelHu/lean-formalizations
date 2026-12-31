module
public import CommutingLifts.LieVerticesKernelLayer
public import CommutingLifts.LieVerticesNorms
public import CommutingLifts.LieVerticesTraceTest

/-!
# Trace descent along a section and ascent from a subgroup of invertible index
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular

namespace Layer
variable {G H M : Type} [Group G] [Group H] (L : Layer G H)
    [AddCommGroup M] [DistribMulAction G M]

theorem sum_stage [Fintype G] [Fintype H] (x : M) :
    ∑ g : L.stage, g.val • x = ∑ u : L.U, u.val • ∑ h, L.inc h • x := by
  rw [← L.factors.sum_comp (fun g : L.stage => g.val • x),Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun u : L.U => fun h : H => u.val • L.inc h • x)]
  apply sum_congr rfl
  intro h _
  rw [← Equiv.sum_comp (L.perm h) (fun u : L.U => u.val • L.inc h • x)]
  apply sum_congr rfl
  intro u _
  change (L.inc h * u.val) • x = (L.shift h u).val • L.inc h • x
  rw [← mul_smul,L.shift_mul]

theorem inc_subgroup [Fintype G] [Fintype H] (x : M)
    (A : Subgroup G) (e : H ≃ A) (he : ∀ h, (e h).val = L.inc h) :
    ∃ b : M, ∑ h : H, L.inc h • b = ∑ g : G, g • x := by
  refine ⟨∑ q : G ⧸ A, (rep q)⁻¹ • x,?_⟩
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => g • x),Norms.sum_cosets A]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr
  · ext; simp
  intro q _
  simp only [Equiv.inv_apply]
  let w := e.trans (Equiv.inv A)
  refine sum_bij' (fun h _ => w h) (fun u _ => w.symm u)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun h _ => w.symm_apply_apply h)
    (fun u _ => w.apply_symm_apply u) ?_
  intro h _
  change L.inc h • (rep q)⁻¹ • x = ((rep q) * (e h).val⁻¹)⁻¹ • x
  rw [he]
  rw [mul_inv_rev,inv_inv,mul_smul]

theorem inc_norm [Fintype G] [Fintype H] (x : M) :
    ∃ b : M, ∑ h : H, L.inc h • b = ∑ g : G, g • x := by
  let e : H ≃ L.inc.range := Equiv.ofBijective L.inc.rangeRestrict
    ⟨fun _ _ h => L.toSection.inj (congrArg Subtype.val h),L.inc.rangeRestrict_surjective⟩
  exact L.inc_subgroup x L.inc.range e (fun _ => rfl)

end Layer

variable {G K Y : Type} [Group G] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y]
    [IsScalarTower K (MonoidAlgebra K G) Y] [Fintype G]

theorem ascent (V : Subgroup G) (unit : (V.index : K) ≠ 0)
    (b : invariantRing G (End K Y)) (x : End K Y)
    (h : ∑ v : V, v.val • x = b.val) : Traced ⊥ b := by
  let ρ := Representation.linHom (act K G Y) (act K G Y)
  have hx : (Norms.sub ρ V).norm x = b.val := by
    rw [Norms.norm_apply]
    exact h
  have hf : b.val ∈ Norms.fixed ρ := fun g => b.property g
  have ht := Norms.index_lifts ρ V hf hx
  rw [from_trivial]
  refine ⟨(V.index : K)⁻¹ • x,?_⟩
  change ∑ g : G, ρ g ((V.index : K)⁻¹ • x) = b.val
  rw [← Norms.norm_apply,map_smul,ht,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ unit]

end Regular

end LieVertices

end
end CommutingLifts
