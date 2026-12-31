module
public import CommutingLifts.LieVerticesAffCharEvaluation

/-!
# Weighted norm on the eigenlattice after ordinary kernel trace
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Norms

variable {G R : Type} [Group G] [CommRing R]
    {V A : Type} [AddCommGroup V] [AddCommGroup A] [Module R V] [Module R A]
    {ρ : Representation R G V} {χ : G →* Rˣ}


theorem twist_sub (ρ : Representation R G V) (χ : G →* Rˣ) :
    sub (twist ρ χ) χ.ker = sub ρ χ.ker := by
  ext k v
  change (↑((χ k.val)⁻¹) : R) • ρ k.val v = ρ k.val v
  rw [show χ k.val = 1 from k.property,inv_one,Units.val_one,one_smul]

theorem character_rep (χ : G →* Rˣ) (c : G ⧸ χ.ker) :
    χ (rep c) = QuotientGroup.kerLift χ c := by
  rw [← QuotientGroup.kerLift_mk χ (rep c),rep_mk]

variable [Fintype G]

def traced (ρ : Representation R G V) (x : V) : fixed ρ :=
  ⟨ρ.norm x,fun g => ρ.self_norm_apply g x⟩

theorem trace_decomposition (ρ : Representation R G V) (χ : G →* Rˣ) (x : V) :
    restrict ρ χ (traced (twist ρ χ) x) =
    ∑ c : G ⧸ χ.ker, (↑((QuotientGroup.kerLift χ c)⁻¹) : R) •
      act ρ χ (rep c) (traced (sub ρ χ.ker) x) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change (twist ρ χ).norm x = _
  rw [norm_cosets _ χ.ker,twist_sub]
  refine Finset.sum_congr ?_ ?_
  · ext c; simp
  intro c _
  simp only [twist,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.smul_apply,character_rep,
    Submodule.coe_smul_of_tower,act_at,traced]
  congr 4
  exact Subsingleton.elim _ _

namespace Chart

variable (d : Chart ρ χ A)


theorem value_trace (x : V) :
    d.value (traced (twist ρ χ) x) =
      ∑ c, (QuotientGroup.kerLift χ c : R) • d.read (traced (sub ρ χ.ker) x) c := by
  let u := traced (sub ρ χ.ker) x
  let ψ := QuotientGroup.kerLift χ
  let e := (LinearMap.proj 1).comp d.read
  change e (restrict ρ χ (traced (twist ρ χ) x)) = _
  rw [trace_decomposition,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.inv (G ⧸ χ.ker))
    (fun c => (ψ c : R) • d.read u c))
  apply sum_congr rfl
  intro c _
  rw [map_smul]
  change (↑((ψ c)⁻¹) : R) • d.read (act ρ χ (rep c) u) 1 =
    (ψ c⁻¹ : R) • d.read u c⁻¹
  rw [d.action,rep_mk,mul_one,map_inv]

end Chart

end
end CommutingLifts.LieVertices.AffChar
