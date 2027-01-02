module
public import WeightBlocks.Phase
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing the cost over phases using the same histogram
-/

@[expose] public section
namespace WeightBlocks
noncomputable section
open Finset

theorem sum_mid (J : ℕ) : ∑ t ∈ range J, mid J t = (J:ℝ) := by
  by_cases h : J = 0
  · simp [h]
  have hp : (J:ℝ) ≠ 0 := by exact_mod_cast h
  let F (t : ℕ) : ℝ := 3/4*t + (t:ℝ)^2/(4*J)
  have he (t : ℕ) : mid J t = F (t+1) - F t := by
    unfold F mid
    push_cast
    ring
  simp only [he, sum_range_sub]
  unfold F
  push_cast
  field_simp
  ring

theorem sum_defects {h J : ℕ} (t : ℕ → Triad h) (x : ℝ) :
    ∑ i ∈ range J, -gain (x*mid J i) (t i).first =
    (∑ i ∈ range J, ((t i).first.sum : ℝ)) - (3:ℝ)^h*x*J := by
  simp only [gain, neg_sub, Triad.length_first, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, sum_sub_distrib, ← mul_sum, sum_mid]

variable {h J : ℕ} {x η : ℝ} {t : ℕ → Triad h} {U : ℕ → ℝ}

def Ledger (J : ℕ) (t : ℕ → Triad h) (x : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ i, i < J → -3 * gain (x*mid J i) (t i).first =
    mid J i * (2*U (i+1) - U i)

def Good (J : ℕ) (t : ℕ → Triad h) (x η : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ i, i < J → Holds (t i) (x*mid J i) (mid J i) (U i) η

theorem ledger_exists (J : ℕ) (t : ℕ → Triad h) (x U₀ : ℝ) :
    ∃ U, U 0 = U₀ ∧ Ledger J t x U := by
  let U : ℕ → ℝ := Nat.rec U₀ fun i z =>
    ((-3*gain (x*mid J i) (t i).first) / mid J i + z)/2
  refine ⟨U, rfl, fun i hi => ?_⟩
  have he : U (i+1) =
      ((-3*gain (x*mid J i) (t i).first) / mid J i + U i)/2 := rfl
  have hp : mid J i ≠ 0 := by linarith only [(mid_bounds hi).1]
  rw [he]
  field_simp
  ring

theorem charge_limit (hj : 0 < J) (hn : 0 ≤ η)
    (hl : Ledger J t x U) (hg : Good J t x η U) :
    ∑ i ∈ range J, charge (x*mid J i) h ≤
      108*((∑ i ∈ range J, ((t i).first.sum:ℝ)) - 3^h*x*J)
         + 48*(U 0+3*η) + J*(180*η) := by
  have hb (i : ℕ) (hi : i ∈ range J) :
      charge (x*mid J i) h ≤ 108 * (-gain (x*mid J i) (t i).first)
           - 48 * (U (i+1)-U i) + 180*η := by
    have hi' := mem_range.mp hi
    have hp := phase_bill (hg i hi') (mid_bounds hi').1 (mid_bounds hi').2 hn (hl i hi')
    linarith only [hp]
  have hsum := sum_le_sum hb
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_defects,
    ← mul_sum, sum_range_sub, sum_const, card_range, nsmul_eq_mul] at hsum
  have hi : J-1 < J := by omega
  have hv := back_bound (hg _ hi) (by linarith only [(mid_bounds hi).1]) (hl _ hi)
  rw [Nat.sub_add_cancel hj] at hv
  linarith only [hsum, hv]

theorem prefix_obstruction {M : ℕ} (hm : 0 < M) (hd : 3^h ∣ M)
    (hx : 1/4 ≤ x) (hy : x ≤ 1) (hn : 0 ≤ η)
    (hl : Ledger (2*M) t x U)
    (hprice : 108*((∑ i ∈ range (2*M), ((t i).first.sum:ℝ)) - 3^h*x*(2*M))
         + 48*(U 0+3*η) + (2*M)*(180*η) < h * ((2*M)/64:ℝ)) :
    ∃ i, i < 2*M ∧ ∃ l, l <+: itinerary (t i) ∧
      mid (2*M) i * (U i + 6*η) < gain (x*mid (2*M) i) l := by
  by_contra! hnex
  have hg : Good (2*M) t x η U := fun i hi l hp => hnex i hi l hp
  have hb := (charges_lower hm hd hx hy).trans (charge_limit (by omega) hn hl hg)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb
  exact hprice.not_ge hb

end
end WeightBlocks
