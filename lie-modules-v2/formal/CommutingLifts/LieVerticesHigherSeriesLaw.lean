module

public import CommutingLifts.LieVerticesHigherSeriesStep

/-!
# Track both actual elementary-divisor families by two series identities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries Profile

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

/-- A law includes the module isomorphisms witnessing its multiplicities.
The generating functions in its two fields are normalized for induction. -/
structure Law (ρ : Rep R G A) (p q : R) (k : ℕ) (U V : PS) where
  f : ℕ → ℕ
  g : ℕ → ℕ
  profile : Profile ρ p q k f g
  first : (1 + X) * gen f + (k : PS) = U
  second : (1 + X) * gen g = V

theorem recover (f : ℕ → ℕ) {U : PS} (h : (1 + X) * gen f = U) :
    positive f = X * U * (1 + X)⁻¹ := by
  rw [← h,positive,mul_comm (1 + X),← mul_assoc X,mul_assoc (X * gen f),
    PowerSeries.mul_inv_cancel (1+X : PS) (by simp),mul_one]

namespace Law

variable {ρ : Rep R G A} {p q : R} {k : ℕ} {U V : PS} (l : Law ρ p q k U V)

theorem series : positive l.f = X * (U - (k : PS)) * (1 + X)⁻¹ ∧
    positive l.g = X * V * (1 + X)⁻¹ :=
  ⟨recover _ (eq_sub_iff_add_eq.mpr l.first),recover _ l.second⟩

variable {B I L : Type} [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L]
    [Module R L] {χ : Option I → G →* B} {κ : Rep R (G × B) L}
    [IsDomain R] [IsPrincipalIdealRing R] [Finite G] [Free R A] [Module.Finite R A]

def extend (a : Line.Sequence χ ρ κ) (s : B) (hs : Generates s)
    (hb : (Fintype.card B : R) = p) (hp : IsSMulRegular A p) (hd : q ∣ p) :
    Law κ p q (Fintype.card I * k) (factor (Fintype.card I + 1) * U)
      (factor (Fintype.card I + 1) * V) := by
  subst p
  refine ⟨_,_,l.profile.step a s hs hp hd,?_,?_⟩
  · rw [step,l.first]
  rw [advance_zero,mul_left_comm,l.second]

end Law
end Series

end
end CommutingLifts.LieVertices.Higher
