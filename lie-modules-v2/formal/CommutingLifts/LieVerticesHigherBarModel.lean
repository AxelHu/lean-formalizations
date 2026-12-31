module

public import CommutingLifts.LieVerticesHigherBarFormula

/-!
# The ordinary normalized inhomogeneous bar differential
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Bar

open Standard

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

theorem twice (n : ℕ) (x : A) : (-1 : R)^n • ((-1 : R)^n • x) = x := by
  rw [← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem signed_zero (n : ℕ) (x : A) : (-1 : R)^n • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact (twice (R := R) n x).symm.trans (by rw [h,smul_zero])
  rintro rfl
  exact smul_zero _

def ordinary (R G : Type) [CommRing R] [Group G] : Model R G where
  idx := ix G
  empty := (model R G).empty
  pt := ()
  unique := (model R G).unique
  d ρ n := (-1 : R)^n • diff R G n ρ
  square ρ n x := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,square,smul_zero,smul_zero]
  natural ρ σ f hf n x := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,natural _ ρ σ f hf]
  start ρ x := by
    rw [LinearMap.smul_apply,signed_zero,first]

theorem ordinary_formula (n : ℕ) (ρ : Rep R G A) (x : Word G n → A)
    (w : Word G (n+1)) :
    (ordinary R G).d ρ (n+1) x w =
      ρ w.2.val (x w.1) + (-1 : R)^(n+1) • faces R G n x w := by
  change (-1 : R)^(n+1) • diff R G (n+1) ρ x w = _
  rw [formula,smul_add,twice,add_comm]

theorem resolves (R G : Type) [CommRing R] [Group G] : (ordinary R G).Resolves := by
  intro A _ _ n x hx
  have h : diff R G (n+2) (coind R G A) x = 0 :=
    (signed_zero (R := R) (n+2) _).mp hx
  obtain ⟨z,hz⟩ := Standard.resolves R G A n x h
  let y : ix G (n+1) → G → A := z
  refine ⟨(-1 : R)^(n+1) • y,?_⟩
  change (-1 : R)^(n+1) • diff R G (n+1) (coind R G A) ((-1 : R)^(n+1) • y) = _
  rw [map_smul,twice]
  exact hz

def iso (n : ℕ) (ρ : Rep R G A) :
    (ordinary R G).H ρ n ≃ₗ[R] GroupH ρ n :=
  (ordinary R G).comparison (resolves R G) n ρ

end Bar

end
end CommutingLifts.LieVertices.Higher
