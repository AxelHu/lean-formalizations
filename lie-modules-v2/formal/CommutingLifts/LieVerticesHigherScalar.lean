module

public import CommutingLifts.LieVerticesHigherCuts

/-!
# The alternating zero and scalar maps for inflated coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tensor

variable (C : Model R G)

variable (ρ : Rep R G A) (p : R)

def scalar : Vertical ρ where
  v b := if b then p • LinearMap.id else 0
  move b := by
    intro g x
    cases b <;> simp
  vanish b x := by cases b <;> simp

theorem post_zero {J : Type} (x : J → A) : post ((scalar ρ p).v false) x = 0 := rfl

theorem post_scalar {J : Type} (x : J → A) :
    post ((scalar ρ p).v true) x = p • x := rfl

theorem d_zero_side (n : ℕ) (x : Tot C n A) :
    back (diff C (scalar ρ p) n false x) = -before C (scalar ρ p) n true (cut C n x).2 := by
  rw [full_back,post_zero,map_zero,zero_sub]
  rfl

theorem d_scalar_side (n : ℕ) (x : Tot C n A) :
    back (diff C (scalar ρ p) n true x) =
      pack C n (p • (cut C n x).1) - before C (scalar ρ p) n false (cut C n x).2 :=
  full_back C _ _ _ _

end Tensor

namespace Line

open Tensor

variable {B : Type} [Group B] [Fintype B] (s : B) (ρ : Rep R G A)

theorem inflated_cyclic :
    cyclic (inflated ρ B) s = scalar ρ (Fintype.card B : R) := by
  have he : period (inflated ρ B) s = (scalar ρ (Fintype.card B : R)).v := by
    funext j
    apply LinearMap.ext
    intro x
    have ht (b : B) : vertical (inflated ρ B) b x = x := by
      change ρ 1 x = x
      rw [map_one,one_apply_eq_self]
    cases j with
    | false => rw [difference,ht,sub_self]; rfl
    | true =>
      rw [norm]
      change ∑ b : B, vertical (inflated ρ B) b x = (Fintype.card B : R) • x
      simp only [ht,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  unfold cyclic
  congr

end Line

end
end CommutingLifts.LieVertices.Higher
