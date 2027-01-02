import EMLow
import EMHigh

/-! # Passing from true real observations to the two finite readers -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

def near (x z ρ : ℝ) : Prop := ∃ m : ℤ, |x-(z+m)| < ρ

theorem near_arc {N D q u : ℕ} {z r ρ : ℝ} (hN : 0 < N)
    (h : near ((q:ℝ)*((u:ℝ)+r)/N) z ρ) (hρ : ρ*N ≤ (D:ℝ)/2) :
    arc N D q u r z := by
  obtain ⟨m,hm⟩ := h
  have hN' : 0 < (N:ℝ) := by positivity
  have ht := mul_lt_mul_of_pos_right hm hN'
  have hf : |(q:ℝ)*((u:ℝ)+r) - (z+m)*N| =
      |(q:ℝ)*((u:ℝ)+r)/N - (z+m)| * N := by
    rw [show (q:ℝ)*((u:ℝ)+r) - (z+m)*N =
            ((q:ℝ)*((u:ℝ)+r)/N - (z+m))*N by rw [sub_mul,div_mul_cancel₀ _ hN'.ne'],
        abs_mul,abs_of_pos hN']
  exact ⟨m,hf.trans_lt (ht.trans_le hρ)⟩

theorem reverse_hit {n k b L q m : ℕ} {r s z ρ ε : ℝ}
    (hb : 0 < b) (hk : k ≤ n) (hq : q ≤ b^k)
    (hs : |s-r| ≤ ε)
    (h : near ((q:ℝ)*b^(n-k)*(((m:ℝ)+r)/b^n)) z ρ)
    (hρ : (ρ+ε)*b^k ≤ (b:ℝ)^(k-L)/2) :
    arc (b^k) (b^(k-L)) q (low b k m) s z := by
  apply near_arc (ρ := ρ+ε) (by positivity) _ (by push_cast; exact hρ)
  rw [reverse_read b q m n k r hb hk] at h
  obtain ⟨l,hl⟩ := h
  refine ⟨l - (q:ℤ) * ((m / b^k : ℕ):ℤ), ?_⟩
  have hN : 0 < (b:ℝ)^k := by positivity
  have he : 0 ≤ ε := (abs_nonneg _).trans hs
  have hd : |(q:ℝ)*(s-r)/b^k| ≤ ε := by
    rw [abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ hN]
    rw [mul_comm ε]
    exact mul_le_mul (by exact_mod_cast hq) hs (abs_nonneg _) hN.le
  rw [abs_lt] at hl ⊢
  rw [abs_le] at hd
  unfold low
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_pow]
  simp only [div_eq_mul_inv] at hl hd ⊢
  constructor <;> linarith

/-- The actual cell of a point can be read forward, even at a terminating
expansion, using the half-open convention. -/
theorem forward_hit {n k b L q m : ℕ} {r z ρ : ℝ}
    (hb : 0 < b) (hk : k ≤ n) (hr : 0 ≤ r) (hs : r < 1)
    (h : near ((q:ℝ)*(((m:ℝ)+r)/b^n)) z ρ)
    (hρ : ρ*b^k ≤ (b:ℝ)^(k-L)/2) :
    forwardArc (b^k) (b^(k-L)) q (high b n k m) z := by
  let d := b^(n-k)
  have hd : 0 < d := pow_pos hb _
  let t := (((m % d : ℕ):ℝ)+r)/d
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    apply (div_lt_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    have : ((m % d : ℕ):ℝ)+1 ≤ d := by exact_mod_cast (Nat.mod_lt m hd)
    linarith
  have he : ((high b n k m:ℝ) + t)*d = (m:ℝ)+r := by
    change ((↑(m/d:ℕ):ℝ) + (((m % d : ℕ):ℝ)+r)/d)*d = _
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    have h' : (d:ℝ)*(m/d:ℕ)+(m%d:ℕ) = (m:ℝ) := by exact_mod_cast Nat.div_add_mod m d
    linarith
  have hd' : (b:ℝ)^k * (d:ℝ) = (b:ℝ)^n := by
    unfold d
    rw [Nat.cast_pow,←pow_add,Nat.add_sub_of_le hk]
  have hx : (q:ℝ)*((high b n k m:ℝ)+t)/(b^k:ℕ) = (q:ℝ)*(((m:ℝ)+r)/b^n) := by
    rw [← he,← hd',Nat.cast_pow]
    field_simp
  rw [← hx] at h
  obtain ⟨l,hl⟩ := near_arc (D := b^(k-L)) (by positivity) h (by push_cast; exact hρ)
  exact ⟨t,l,ht,ht',hl⟩

end Empirical
