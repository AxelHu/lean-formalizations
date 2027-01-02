module
public import TriplePrice.RootDistance

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] (w : Profile.Value K) {z : K} {p n : ℕ}

theorem int_ok (a : ℤ) : (scalarLevel w).ok a 0 := by
  cases a with
  | ofNat j => simpa using (scalarLevel w).natural j
  | negSucc j =>
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using
      (scalarLevel w).neg ((scalarLevel w).natural (j+1))

variable [CharZero K]

theorem small_inverse (hp : p.Prime) (hw : w.v p = 1)
    (i : ℕ) (hi : 0 < i) (hlt : i < p) : (scalarLevel w).ok (i : K)⁻¹ 0 := by
  have hn : (i : K) ≠ 0 := by exact_mod_cast hi.ne'
  intro _
  rw [inverse w hn, neg_nonneg]
  obtain ⟨a,b,he⟩ := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hi hlt)).isCoprime
  have e : (a:K)*p + (b:K)*i = 1 := by exact_mod_cast he
  by_contra! hi'
  have h₁ : (scalarLevel w).ok (p:K) 1 := fun _ => hw.ge
  have h₂ : (scalarLevel w).ok (i:K) (w.v i) := fun _ => le_rfl
  let r := min 1 (w.v i)
  have hs := (scalarLevel w).add
    ((scalarLevel w).times (int_ok w a) h₁ (show r ≤ 0+1 by simp [r]))
    ((scalarLevel w).times (int_ok w b) h₂ (by simp [r]))
  rw [e] at hs
  have ht := hs one_ne_zero
  rw [w.one] at ht
  exact (lt_min zero_lt_one hi').not_ge ht

theorem separation (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(n+1))) {i m : ℕ} (hi : i ≤ n) (hm : ¬p ∣ m) :
    w.v (1-z^(p^i*m)) = (p:ℝ)^i*w.v (1-z) := by
  have he : p^(n+1) = p^i * p^(n-i+1) := by rw [← pow_add, show i+(n-i+1) = n+1 by omega]
  have h := hz.pow (pow_pos hp.pos _) he
  have hc : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hm).symm
  rw [pow_mul, distance w hp hw (h.pow_of_coprime _ (hc.pow_right _)), distance w hp hw hz]
  have hn : (p:ℝ)^n = (p:ℝ)^i * (p:ℝ)^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  have h₀ := (p_pos hp.two_le).ne'
  rw [hn]
  field_simp

end TriplePrice.Charged.Roots
