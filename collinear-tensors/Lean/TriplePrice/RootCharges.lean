module
public import TriplePrice.RootBlocks
public import TriplePrice.BatchCollapse

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] {w : Profile.Value K}
    {p r : ℕ} {z ε : K} {c : ℝ}

def phase (p r : ℕ) (z : K) := (z^(p^r))^p

def correction (p r : ℕ) (z : K) :=
  factor z (p^r) * (z^(p^r)-1) * (phase p r z-1)⁻¹

/-- In the long top branch `row` already divides by the p-th power
of the length-g factor. Undo that division before applying the
normalizer of the length-pg polynomial. -/
def scale (p r : ℕ) (z : K) (c : ℝ) (ε : K) :=
  if c ≤ B p then (phase p r z-1)⁻¹ else
    (factor z (p^r))^p * (factor z (p^(r+1)))⁻¹ * ε⁻¹

theorem product_recip (g : ℕ) (z : K) :
    ∏ i ∈ range (g-1), recip z (i+1) = (factor z g)⁻¹ := by
  rw [factor, ← prod_inv_distrib]
  rfl

theorem primitive_phase (hp : p.Prime) (hz : IsPrimitiveRoot z (p^(r+2))) :
    IsPrimitiveRoot (phase p r z) p := by
  unfold phase
  rw [← pow_mul]
  exact hz.pow (pow_pos hp.pos _) (by rw [pow_succ,pow_succ])

variable [CharZero K]

theorem phase_value (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(r+2))) :
    phase p r z-1 ≠ 0 ∧ w.v (phase p r z-1) = A p := by
  have h := primitive_phase hp hz
  have hn := h.ne_one hp.one_lt
  refine ⟨sub_ne_zero.mpr hn, ?_⟩
  rw [switch w hn.symm]
  have h₁ : IsPrimitiveRoot (phase p r z) (p^(0+1)) := by simpa using h
  simpa only [pow_zero,div_one] using distance w hp hw h₁

theorem correction_value (hp : p.Prime) (hw : w.v p = 1)
    (hr : 0 < r) (hz : IsPrimitiveRoot z (p^(r+2))) :
    correction p r z ≠ 0 ∧ w.v (correction p r z) = linearCost p (r+2) := by
  obtain ⟨h₀,h₁⟩ := factor_value hp hw hr 1 hz
  obtain ⟨hu,hd⟩ := depth (s := 1) hp hw hz
  have h₂ := sub_ne_zero.mpr (hu.ne_one (one_lt_pow₀ hp.one_lt (by omega)))
  obtain ⟨h₃,h₄⟩ := phase_value hp hw hz
  unfold correction
  refine ⟨mul_ne_zero (mul_ne_zero h₀ h₂) (inv_ne_zero h₃),?_⟩
  rw [w.mul (mul_ne_zero h₀ h₂) (inv_ne_zero h₃),w.mul h₀ h₂, inverse w h₃,h₁,hd,h₄,
    linearCost, B, Nat.cast_add, Nat.cast_ofNat, pow_one]
  ring

theorem physical_iff (hp : p.Prime) (hw : w.v p = 1)
    (hr : 0 < r) (hz : IsPrimitiveRoot z (p^(r+2))) :
    (scalarLevel w).ok (correction p r z) 0 ↔ p+2 ≤ r+2 := by
  obtain ⟨h₀,h₁⟩ := correction_value hp hw hr hz
  change (correction p r z ≠ 0 → 0 ≤ _) ↔ _
  rw [imp_iff_right h₀,h₁,(sign_cost hp.two_le _).1]

theorem scale_value (hp : p.Prime) (hw : w.v p = 1)
    (hr : 0 < r) (hz : IsPrimitiveRoot z (p^(r+2))) (hε : ε ≠ 0) (hc : w.v ε = c) :
    scale p r z c ε ≠ 0 ∧ w.v (scale p r z c ε) =
      if c ≤ B p then -A p else -(((p:ℝ)-1)*B p + c) := by
  unfold scale
  by_cases h : c ≤ B p
  · obtain ⟨hn,hd⟩ := phase_value hp hw hz
    rw [ite_eq_left h, ite_eq_left h, inverse w hn, hd]
    exact ⟨inv_ne_zero hn,rfl⟩
  rw [ite_eq_right h, ite_eq_right h]
  obtain ⟨h₀,h₁⟩ := factor_value hp hw hr 1 hz
  obtain ⟨h₂,h₃⟩ := factor_value hp hw (Nat.succ_pos r) 0 hz
  have h₄ := mul_ne_zero (pow_ne_zero p h₀) (inv_ne_zero h₂)
  refine ⟨mul_ne_zero h₄ (inv_ne_zero hε),?_⟩
  rw [w.mul h₄ (inv_ne_zero hε), w.mul (pow_ne_zero p h₀) (inv_ne_zero h₂),
    power w h₀, inverse w h₂, inverse w hε, h₁,h₃,hc, Nat.cast_succ,B,A]
  have h₅ : (p:ℝ)-1 ≠ 0 := by linarith [p_real hp.two_le]
  have h₆ := (p_pos hp.two_le).ne'
  field_simp
  ring

end TriplePrice.Charged.Roots
