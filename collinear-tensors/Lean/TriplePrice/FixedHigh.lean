module
public import TriplePrice.LowRow

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable (H : Level R) {z X : R} {g k n : ℕ} {a b d c : ℝ}

/-- Hold the opposing low digit fixed. The last factor is estimated
without polynomial interpolation or division by p. The error before
interpolation is bounded below by the minimum of the two available budgets. -/
theorem fixed_high (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u b d)
    (ha : H.ok ((z^g)^(n+1)-1) a) (hx : H.ok (X-1) c) (s j : ℕ)
    (hd : 0 ≤ d) (hb : d ≤ b) (hc : b ≤ c) (hca : c ≤ a)
    (μ : R) (hμ : H.ok μ (-(n*b+c))) :
    let S := (z^g)^s * X
    let T := row z g (n+1) u (z^k*S) μ
    let T' := row z g (n+1) u (z^k*(S*(z^g)^j)) μ
    H.ok T 0 ∧ H.ok T' 0 ∧ H.ok (T'-T) (min (b-d) (a-c)) := by
  intro S T T'
  have hb₀ := hd.trans hb
  have hb' := H.mono hx hc
  have hs := H.near_one hb₀ (H.near_pow hb₀ hr.level s) hb'
  have h₀ := base_charge H hb₀ hr.level hx hc n
  have h₁ := shift_charge H hb₀ hr.level hb' ha s
  have hT := H.add (H.mono h₁ (add_le_add le_rfl hca)) h₀
  rw [sub_add_cancel] at hT
  have h₂ := shift_charge H hb₀ hr.level hs ha j
  rw [mul_comm ((z^g)^j)] at h₂
  exact collapse_pair H hk u hr hs (H.near_one hb₀ hs (H.near_pow hb₀ hr.level j))
    le_rfl hb hd (n+1) (sub_nonneg.mpr hca) (H.times hT hμ (by linarith))
    (H.times h₂ hμ (by linarith))

end TriplePrice.Charged
