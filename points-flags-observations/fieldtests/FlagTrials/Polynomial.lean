import FlagTrials.Powers

/-! # A polynomial menu of representative exponent vectors -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Polynomial

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

def choices (n : ℕ) := Finset.Icc (-((n:ℤ)^2)) ((n:ℤ)^2)
abbrev Index (d n : ℕ) := Fin (n+1) × (Fin d → ↥(choices n))
def amount (d n : ℕ) := Fintype.card (Index d n)

lemma amount_poly (d n : ℕ) : amount d n + 1 ≤ (n+2)^(3*d+1) := by
  have ht : (choices n).card = 2*n^2+1 := by
    rw [choices,Int.card_Icc]
    rw [show (n:ℤ)^2 + 1 - -((n:ℤ)^2) = ↑(2*n^2+1:ℕ) by push_cast;ring]
    exact Int.toNat_natCast _
  have hp : (2*n^2+1)^d ≤ ((n+2)^3)^d := Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (n^3)]) d
  rw [amount,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,ht,pow_succ (n+2),pow_mul,mul_comm _ (n+2)]
  have hq : 1 ≤ ((n+2)^3)^d := Nat.succ_le_of_lt (by positivity)
  nlinarith [Nat.mul_le_mul_left (n+1) hp]

lemma cheap (d : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, priceAt n (amount d n) ≤ ε*n := by
  have ht := negligible (β := 1) one_pos (Eventually.of_forall (amount_poly d))
  simp only [Real.rpow_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hp
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn).le

theorem simultaneous (μ : Measure Ω)
    (P : ℕ → ℕ → Powers d → ℝ → Ω → Prop)
    (h : ∀ n k z t, μ {x | ¬P n k z t x} ≤ 4 * mass (-t)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n, ∀ z, short n z →
      P n k z (priceAt n (amount d n)) x := by
  let f (n : ℕ) := (Fintype.equivFin (Index d n)).symm
  have h₁ := MeshCounts.together (N := amount d) μ
    (fun n i ↦ P n (f n i).1.val (fun j ↦ ((f n i).2 j).val))
    (fun n _ t ↦ h n _ _ t)
  filter_upwards [h₁] with x hx
  filter_upwards [hx] with n hn k hk z hz
  let w : Index d n := (⟨k,Nat.lt_succ_of_le hk⟩,
    fun j ↦ ⟨z j,Finset.mem_Icc.mpr (abs_le.mp (hz j))⟩)
  have h₂ := hn ((f n).symm w)
  rw [Equiv.apply_symm_apply] at h₂
  exact h₂

end Polynomial

end FlagTrials
end
