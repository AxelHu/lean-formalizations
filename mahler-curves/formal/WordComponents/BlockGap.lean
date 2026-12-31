import WordComponents.ExtraLine
import WordComponents.Substitutions
import WordComponents.Separation

/-! Explicit entropy gap. We hide two whole words. This uses the
smaller of the two constants in the paper. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

def eta : ℝ := 2 * ((4:ℝ)^25)⁻¹ * log 2 / 25

theorem eta_pos : 0 < eta := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  unfold eta
  positivity

theorem eta_lt : eta < 1/4 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold eta
  linarith

theorem masked_bits {u v : Block} (hne : u ≠ v) (k : ℕ) :
    mlen k * eta ≤ info (id : PairWord (mlen k) → PairWord (mlen k)) - info (reveal u v k) := by
  have h := merge_loss hne
  rw [fair,pair_card,Nat.cast_pow,Nat.cast_ofNat,pair_info] at h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  have hm : (mlen k:ℝ) = (k:ℝ)*25 := by rw [mlen_eq]; push_cast; rfl
  rw [pair_info,hm,eta]
  push_cast at *
  linarith [reveal_info u v k]

theorem finite_upper (k : ℕ) :
    G (mlen k) + mlen k * eta ≤ (mlen k:ℝ) * log 4 := by
  obtain ⟨u,v,h,hv⟩ := alternatives (show (0:ℝ) < 1 by norm_num)
  have hn : u ≠ v := fun he => hv (by rw [he])
  have hu : G (mlen k) ≤ info (reveal u v k) := info_mono (reveal_graph h k)
  have he := masked_bits hn k
  rw [pair_info] at he
  linarith

theorem finite_lower (hx : Faithful x) (hz : Whole Z) (he : (x,val Q x) ∈ Z) (k : ℕ) :
    G (mlen k) + mlen k * eta ≤ H Z (mlen k) := by
  obtain ⟨a,ha,hA⟩ := extra_line hx hz he
  obtain ⟨u,v,h,hv⟩ := alternatives ha.1
  have hn : u ≠ v := fun h => hv (by rw [h])
  have hm : info (id : PairWord (mlen k) → PairWord (mlen k)) ≤
      info (MahlerCurves.join (reveal u v k) (observe Z)) := by
    apply info_mono
    intro i j hij
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij
    exact (separate ha hv k i j h₁).2 (observe_vertical hA i j h₂)
  have hr := monotone_reveal fair_law fair_pos onQ (reveal u v k) (observe Z)
    (reveal_graph h k) (observe_refines_Q hx he)
  change info (MahlerCurves.join (reveal u v k) (observe Z)) - info (reveal u v k) ≤ H Z (mlen k) - G (mlen k) at hr
  linarith [masked_bits hn k]

theorem bit_floor (n : ℕ) : (n:ℝ)*log 2 ≤ G n := by
  let B := fun u : PairWord n => u.2
  have hi : info (id : PairWord n → PairWord n) ≤ info (MahlerCurves.join onQ B) := by
    apply info_mono
    intro i j h
    have h₂ : i.2 = j.2 := (Prod.mk.inj h).2
    have h₁ := (Prod.mk.inj h).1
    unfold onQ at h₁
    rw [h₂] at h₁
    exact Prod.ext (bits_injective (add_right_cancel h₁)) h₂
  have he := hi.trans (info_sub _ _)
  rw [pair_info] at he
  let C := fun _ : Bits n => ()
  have hB : info B ≤ info (id : Bits n → Bits n) := by
    have hs : info B = info (MahlerCurves.both C (id : Bits n → Bits n)) := by
      apply info_equal
      intro i j
      simp [MahlerCurves.both,C,B]
    rw [hs,info_both]
    have hu : info C = 0 := by
      have hm : ∀ i, MahlerCurves.mass (fair (Ω := Bits n)) C (C i) = 1 := by
        intro i
        have hh : MahlerCurves.cell Finset.univ C (C i) = Finset.univ := by ext; simp [C]
        rw [MahlerCurves.mass,hh]
        exact fair_law.total
      simp [info,MahlerCurves.entropy,hm]
    rw [hu,zero_add]
  rw [full_info,bit_card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hB
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at he
  unfold G
  push_cast at he
  linarith

end WordComponents
