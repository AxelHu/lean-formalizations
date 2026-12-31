module
public import CommutingLifts.LieVerticesAffCharMoments

/-!
# The norm ideal in the full twisted fixed space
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

variable [Fintype G]

namespace Chart

variable (d : Chart ρ χ A)

open scoped Pointwise

variable [IsDomain R]

include d in
theorem norm_range {p : ℕ} [Fact p.Prime] (h : Source.Elementary G p) (g : G)
    (hg : χ g ≠ 1) (hr : byKernel ρ χ ≤ LinearMap.range (sub ρ χ.ker).norm) :
    LinearMap.range (twist ρ χ).norm = (1 - (χ g : R)) • eig ρ χ := by
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := d.weighted_sum (traced (sub ρ χ.ker) x) _ (divides h χ g hg)
    obtain ⟨z,hz⟩ := d.value_surjective g hg a
    refine ⟨z.val,z.property,?_⟩
    suffices hs : (1 - (χ g : R)) • z = traced (twist ρ χ) x from
      congrArg (fun w : eig ρ χ => w.val) hs
    apply d.value_injective
    rw [map_smul,hz,d.value_trace,ha]
  · rintro ⟨z,hz,rfl⟩
    let w : eig ρ χ := ⟨z,hz⟩
    obtain ⟨x,hx⟩ := d.produce hr g (d.value w)
    refine ⟨x,?_⟩
    suffices hs : traced (twist ρ χ) x = (1 - (χ g : R)) • w from
      congrArg (fun u : eig ρ χ => u.val) hs
    apply d.value_injective
    rw [map_smul,hx]

end Chart

end
end CommutingLifts.LieVertices.AffChar
