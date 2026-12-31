module

public import CommutingLifts.LieVerticesSmithRestriction

/-!
# From stabilizer norms to an equivariant family

Take one point in every orbit. Lift the value there by its
stabilizer norm and set the lift to zero elsewhere. The family
trace then recovers the original values on all orbits.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Norms MulAction

variable {G X R M : Type} [Group G] [MulAction G X] [CommRing R]
    [AddCommGroup M] [Module R M]

def representative (G : Type) [Group G] [MulAction G X] (x : X) : X :=
  (Quotient.mk (orbitRel G X) x).out

theorem rep_orbit (G : Type) [Group G] [MulAction G X] (x : X) :
    ∃ g : G, g • x = representative G x := by
  apply mem_orbit_iff.mp
  apply orbitRel_apply.mp
  exact Quotient.eq.mp (Quotient.out_eq _)

theorem rep_step (g : G) (x : X) : representative G (g • x) = representative G x := by
  unfold representative
  exact congrArg Quotient.out (Quotient.eq.mpr (orbitRel_apply.mpr (mem_orbit x g)))

def sparse (G : Type) [Group G] [MulAction G X] (u : X → M) (x : X) : M :=
  if representative G x = x then u x else 0

variable [Fintype G] (ρ : Representation R G M)

def familyTrace (u : X → M) (x : X) : M := ∑ g : G, ρ g (u (g⁻¹ • x))

theorem family_move (u : X → M) (g : G) (x : X) :
    familyTrace ρ u (g • x) = ρ g (familyTrace ρ u x) := by
  unfold familyTrace
  rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft g)]
  apply sum_congr rfl
  intro k _
  simp only [Equiv.coe_mulLeft,mul_inv_rev,mul_smul,inv_smul_smul,map_mul,mul_apply_eq_comp]

theorem on_representative (u : X → M) {x : X} (hx : representative G x = x) :
    familyTrace ρ (sparse G u) x = (sub ρ (stabilizer G x)).norm (u x) := by
  unfold familyTrace
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ stabilizer G x),norm_apply]
  have hz (g : {g : G // ¬g ∈ stabilizer G x}) :
      ρ g.val (sparse G u (g.val⁻¹ • x)) = 0 := by
    have h : x ≠ g.val⁻¹ • x := by
      intro he
      exact g.property (mem_stabilizer_iff.mpr
        ((congrArg (fun y => g.val • y) he).trans (smul_inv_smul _ _)))
    rw [sparse,rep_step,hx,ite_eq_right h,map_zero]
  simp only [hz,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro g _
  have h := mem_stabilizer_iff.mp ((stabilizer G x).inv_mem g.property)
  rw [h,sparse,ite_eq_left hx]
  rfl

theorem family_lift (h : Covered ρ) (v : X → M) (hv : ∀ g : G, ∀ x, v (g • x) = ρ g (v x)) :
    ∃ u : X → M, ∀ x, familyTrace ρ u x = v x := by
  have hf (x : X) : v x ∈ fixed (sub ρ (stabilizer G x)) := by
    intro g
    change ρ g.val (v x) = v x
    rw [← hv,mem_stabilizer_iff.mp g.property]
  choose u hu using fun x => h (stabilizer G x) (hf x)
  refine ⟨sparse G u,?_⟩
  intro x
  obtain ⟨g,hg⟩ := rep_orbit G x
  have hm : representative G (g • x) = g • x := (rep_step _ _).trans hg.symm
  have he := (on_representative ρ u hm).trans (hu _)
  rw [family_move,hv] at he
  have ha := congrArg (ρ g⁻¹) he
  simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] using ha

end
end CommutingLifts.LieVertices.Smith
