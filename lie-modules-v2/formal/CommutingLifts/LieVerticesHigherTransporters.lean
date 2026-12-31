module

public import CommutingLifts.LieVerticesHigherImprimitivity

/-!
# A constructive inverse to evaluation on orbit representatives
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {X : Type} [MulAction G X]

open MulAction Norms

namespace Fibres

variable {ρ : Rep R G M} {σ : (x : X) → Rep R (stabilizer G x) A}
    (S : Fibres ρ σ)

variable (y : (i : Orbits G X) → induced (σ i.out))

omit [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] in
theorem unique {x : X} {i j : Orbits G X} {g w : G}
    (h : w • x = i.out) (k : g • x = j.out) : i = j := by
  have hi : Quotient.mk (orbitRel G X) x = i := by
    rw [← i.out_eq]
    exact (Quotient.eq.mpr (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨w,h⟩))).symm
  have hj : Quotient.mk (orbitRel G X) x = j := by
    rw [← j.out_eq]
    exact (Quotient.eq.mpr (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g,k⟩))).symm
  exact hi.symm.trans hj

/-- Inverting a single transporter suffices to fill a coordinate. -/
theorem fill (x : X) :
    ∃ v : M, ∀ (i : Orbits G X) (g : G), g • x = i.out →
      S.e (ρ g v) i.out = (y i).val g := by
  obtain ⟨i,w,hw⟩ := reach G x
  let z := S.e.symm (fun _ => (y i).val w)
  let v := ρ w⁻¹ z
  refine ⟨v,?_⟩
  intro j g hg
  have hij := unique hw hg
  subst j
  let b : stabilizer G i.out := ⟨g*w⁻¹,mem_stabilizer_iff.mpr (by
    rw [mul_smul,← hw,inv_smul_smul,hg,hw])⟩
  have hb : b.val*w = g := inv_mul_cancel_right g w
  have he : S.e (ρ w v) i.out = (y i).val w := by
    change S.e (ρ w (ρ w⁻¹ z)) i.out = _
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    exact congrFun (S.e.apply_symm_apply _) i.out
  rw [← hb,map_mul,mul_apply_eq_comp,S.stable,he,(y i).property]

theorem surjective : Function.Surjective S.assemble := by
  intro v
  choose w hw using S.fill v
  let f := fun x => S.e (w x) x
  refine ⟨S.e.symm f,?_⟩
  funext i
  apply Subtype.ext
  funext g
  let x := g⁻¹ • i.out
  have hx : g • x = i.out := smul_inv_smul g i.out
  have he := S.depends g x (S.e.symm f) (w x) (congrFun (S.e.apply_symm_apply f) x)
  rw [hx] at he
  exact he.trans (hw x i g hx)

end Fibres

end
end CommutingLifts.LieVertices.Higher
