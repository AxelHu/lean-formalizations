module
public import TriplePrice.AnchorColumns
public import TriplePrice.DigitBinomial

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}


/-- An additive valuation on the coefficient field determines a level.
The upper value assigned to zero by the total real function is unused. -/
def scalarLevel (v : Profile.Value K) : Level K where
  ok x a := x ≠ 0 → a ≤ v.v x
  zero _ h := (h rfl).elim
  one _ := v.one.ge
  mono hx h hn := h.trans (hx hn)
  sub {x y a} hx hy hn := by
    rw [sub_eq_add_neg] at hn ⊢
    rcases v.add hn with h|h
    · exact (hx h.1).trans h.2
    have h₁ := h.2
    rw [v.neg (neg_ne_zero.mp h.1)] at h₁
    exact (hy (neg_ne_zero.mp h.1)).trans h₁
  mul hx hy hn := by
    have h₁ := left_ne_zero_of_mul hn
    have h₂ := right_ne_zero_of_mul hn
    rw [v.mul h₁ h₂]
    exact add_le_add (hx h₁) (hy h₂)

def fall (X : I → Fin p) (i : ℕ) : I → K :=
  ∏ j ∈ range i, (digit X - (j : I → K))

theorem fall_step (X : I → Fin p) (i : ℕ) :
    fall (K := K) X (i+1) = fall X i * (digit X - (i : I → K)) := by
  rw [fall,prod_range_succ,fall]

theorem fall_zero (X : I → Fin p) : fall (K := K) X 0 = 1 := by simp [fall]

theorem fall_vanish (X : I → Fin p) {i : ℕ} (hi : p ≤ i) : fall (K := K) X i = 0 := by
  funext s
  rw [fall,Finset.prod_apply]
  have h₁ : (X s).val ∈ range i := mem_range.mpr ((X s).isLt.trans_le hi)
  exact prod_eq_zero h₁ (by simp [digit])

/-- Finite linear combinations at a given charge. The basis is the
falling factorial basis, with separate degree bounds below p. -/
inductive Expansion (v : Level K) (X Y : I → Fin p) (r s h : ℝ) : (I → K) → Prop
  | zero : Expansion v X Y r s h 0
  | atom (i j : ℕ) (hi : i < p) (hj : j < p) (a : K)
      (ha : v.ok a (h + i*r + j*s)) :
      Expansion v X Y r s h ((fun _ => a)*fall X i*fall Y j)
  | sub {f g} (hf : Expansion v X Y r s h f) (hg : Expansion v X Y r s h g) :
      Expansion v X Y r s h (f-g)

namespace Expansion
variable {v : Level K} {X Y : I → Fin p} {r s h t : ℝ} {f g : I → K}

theorem term (i j : ℕ) (a : K) (ha : v.ok a (h+i*r+j*s)) :
    Expansion v X Y r s h ((fun _ => a)*fall X i*fall Y j) := by
  by_cases h₁ : i < p
  · by_cases h₂ : j < p
    · exact atom i j h₁ h₂ a ha
    rw [fall_vanish Y (le_of_not_gt h₂),mul_zero]
    exact zero
  rw [fall_vanish X (le_of_not_gt h₁),mul_zero,zero_mul]
  exact zero

theorem lower (hf : Expansion v X Y r s h f) (ht : t ≤ h) : Expansion v X Y r s t f := by
  induction hf with
  | zero => exact zero
  | atom i j _ _ a ha => exact term i j a (v.mono ha (by linarith))
  | sub _ _ ih ih' => exact ih.sub ih'

theorem add (hf : Expansion v X Y r s h f) (hg : Expansion v X Y r s h g) :
    Expansion v X Y r s h (f+g) := by
  simpa using hf.sub (zero.sub hg)

theorem scale (hf : Expansion v X Y r s h f) {a : K} (ha : v.ok a t) :
    Expansion v X Y r s (t+h) ((fun _ => a)*f) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | atom i j _ _ b hb =>
    rw [← mul_assoc,← mul_assoc]
    exact term i j (a*b) (v.times ha hb (by linarith))
  | sub _ _ ih ih' =>
    rw [mul_sub]
    exact ih.sub ih'

end Expansion
end TriplePrice.Charged
