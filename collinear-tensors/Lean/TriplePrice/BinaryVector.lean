module
public import TriplePrice.BinaryHigh

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]

variable (H : Level R) {z X α μ ρ v : R} {g k K : ℕ} {c : ℝ}
variable {u u' : ℕ → R}

/-- One normalized long input vector in the physical power basis.
Z=1 is the uncorrected specialization. -/
def bitVector (z : R) (g K l h : ℕ) (u u' : ℕ → R)
    (c : ℝ) (ρ α μ v Y Z : R) :=
  newton z K Y * ρ *
    ((divided z g u Y - (z^g-1)*v*(Z-1))*α)^l *
    (topBit z g u u' c μ Y Z)^h

variable {J : Type*} [Fintype J]

theorem bit_vector (hk : k < g)
    (hr : BlockRoots H z g u (1/2) (1/4))
    (hr' : BlockRoots H (z^2) g u' 1 (1/2))
    (hx : H.ok (X-1) c) (hxx : X^2=1) (hc : 1/4 < c) (hca : c ≤ 1)
    (s j l h : ℕ) (hv : v*((z^g)^2-1) = 1)
    (L : Layers J) (hL : L.cap ≤ 1/4)
    (hz : ∀ i < K, H.ok (z^k-z^i) (L.cost i k))
    (hρ : H.ok ρ (-L.total K)) (hα : H.ok α (-min c (1/2)))
    (hμ : H.ok μ (if c ≤ 1/2 then -1 else -(1/2+c))) :
    let η := z^g
    let Q := η^s * X
    let V := bitVector z g K l h u u' c ρ α μ v
    H.Close (bitGain c) (V (z^k*Q) 1) (V (z^k*(Q*η^j)) ((η^2)^j)) := by
  intro η Q V
  have hm : 1/4 ≤ min c (1/2) := le_min hc.le (by norm_num)
  have hm' : min c (1/2) ≤ 1/2 := min_le_right ..
  have hQ : H.ok (Q-1) (min c (1/2)) :=
    H.near_one (by linarith) (H.near_pow (by linarith) (H.mono hr.level hm') s)
      (H.mono hx (min_le_left ..))
  have hZ : H.ok (η^2-1) 1 := by
    have he : (z^2)^g=η^2 := by unfold η;rw [← pow_mul, Nat.mul_comm,pow_mul]
    rw [← he]
    exact hr'.level
  have hD : H.ok (Q*η^j-Q) (1/2) := by
    rw [← mul_sub_one]
    exact H.times (H.near (by linarith) hQ) (H.near_pow (by norm_num) hr.level j) (by simp)
  have low : H.Close (1/2-L.cap)
      (newton z K (z^k*Q)*ρ) (newton z K (z^k*(Q*η^j))*ρ) :=
    low_row H L hr.base hz ρ hρ (H.mono hQ (by linarith)) hD (by linarith)
  have mid := fixed_correction H hk u hr hQ hm' hm (by norm_num) α hα j
    (H.mono hZ (by norm_num : (1:ℝ)/2 ≤ 1)) v hv
  have hi := topBit_close H hk hr hr' hx hxx hca s j hμ
  have h₁ : bitGain c ≤ 1/2-L.cap := min_le_of_left_le (by linarith)
  have h₂ : bitGain c ≤ 1/2-1/4 := min_le_of_left_le (by norm_num)
  unfold V bitVector
  rw [sub_self,mul_zero,sub_zero]
  exact ((low.weaken h₁).mul ((Level.Close.weaken mid h₂).pow l)).mul (hi.pow h)

end TriplePrice.Charged
