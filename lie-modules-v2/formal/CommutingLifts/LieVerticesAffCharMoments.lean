module
public import CommutingLifts.LieVerticesAffCharTrace
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# The exact Fourier coefficient ideal from the two-point difference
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


theorem weighted_sum (x : byKernel ρ χ) (q : R)
    (hd : ∀ c, q ∣ 1 - (QuotientGroup.kerLift χ c : R)) :
    ∃ a : A, q • a = ∑ c, (QuotientGroup.kerLift χ c : R) • d.read x c := by
  choose t ht using hd
  refine ⟨-(∑ c, t c • d.read x c),?_⟩
  rw [smul_neg,smul_sum]
  simp only [smul_smul,← ht,sub_smul,one_smul,sum_sub_distrib,d.total,zero_sub,neg_neg]

def pair (c : G ⧸ χ.ker) (a : A) (b : G ⧸ χ.ker) : A :=
  (if b = 1 then a else 0) - (if b = c then a else 0)

omit [Module R A] in
theorem pair_sum (c : G ⧸ χ.ker) (a : A) : (∑ b, pair (χ := χ) c a b) = 0 := by
  simp [pair,sum_sub_distrib]

theorem pair_weight (c : G ⧸ χ.ker) (a : A) :
    (∑ b, (QuotientGroup.kerLift χ b : R) • pair (χ := χ) c a b) =
      (1 - (QuotientGroup.kerLift χ c : R)) • a := by
  simp [pair,smul_sub,sub_smul,smul_ite,sum_sub_distrib]

theorem produce (hr : byKernel ρ χ ≤ LinearMap.range (sub ρ χ.ker).norm)
    (g : G) (a : A) :
    ∃ x : V, d.value (traced (twist ρ χ) x) = (1 - (χ g : R)) • a := by
  let c : G ⧸ χ.ker := g
  obtain ⟨z,hz⟩ := d.lift _ (pair_sum (χ := χ) c a)
  obtain ⟨x,hx⟩ := hr z.property
  have he : traced (sub ρ χ.ker) x = z := Subtype.ext hx
  refine ⟨x,?_⟩
  rw [d.value_trace,he,hz,pair_weight]
  rfl

end Chart

end
end CommutingLifts.LieVertices.AffChar
