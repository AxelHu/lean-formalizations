import Shorten.Transfer
import Wagers.Rates

/-! # Disjoint reading times and the Lyapunov sum -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Summation

variable {d k : ℕ} {e : Block d} {s D : ℝ} {l : Fin d}

def clock (e : Block d) (h : k ≤ d) (n : ℕ) : ℝ :=
  if hn : n < k then (e (Fin.castLE h ⟨n,hn⟩))⁻¹ else 0

def late (e : Block d) (h : k ≤ d) (i : Fin k) := clock e h i.val

def early (e : Block d) (h : k ≤ d) (i : Fin k) := clock e h (i.val+1)

def total (e : Block d) (h : k ≤ d) (c : ℕ → ℝ) :=
  ∑ i : Fin k, (late e h i - early e h i) * c (i.val+1)

lemma by_parts (e : Block d) (h : k ≤ d) {c : ℕ → ℝ} (hc : c 0 = 0) :
    total e h c = ∑ i : Fin k, late e h i * (c (i.val+1) - c i.val) := by
  have hs : ∑ i : Fin k, (clock e h i.val * c i.val -
      clock e h (i.val+1) * c (i.val+1)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ clock e h i*c i - clock e h (i+1)*c (i+1)),
      Finset.sum_range_sub' (fun i ↦ clock e h i * c i)]
    simp [hc,clock]
  apply sub_eq_zero.mp
  unfold total
  rw [← Finset.sum_sub_distrib,← hs]
  apply Finset.sum_congr rfl
  intro i _
  unfold early late
  ring

lemma late_eq (e : Block d) (h : k ≤ d) (i : Fin k) :
    late e h i = (e (Fin.castLE h i))⁻¹ := dif_pos i.isLt

lemma clock_nn (hp : ∀ i, 0 < e i) (h : k ≤ d) (n) : 0 ≤ clock e h n := by
  unfold clock
  split
  · exact inv_nonneg.mpr (hp _).le
  exact le_rfl

lemma decreases (hp : ∀ i, 0 < e i) (he : StrictMono e) (h : k ≤ d) :
    Antitone (clock e h) := by
  intro n m hnm
  by_cases hm : m < k
  · have hn := hnm.trans_lt hm
    rw [clock,dif_pos hm,clock,dif_pos hn]
    exact (inv_le_inv₀ (hp _) (hp _)).mpr (he.monotone (Fin.le_def.mpr hnm))
  rw [clock,dif_neg hm]
  exact clock_nn hp _ _

lemma separated (hp : ∀ i, 0 < e i) (he : StrictMono e) (h : k ≤ d) (i : Fin k) :
    early e h i < late e h i := by
  rw [late_eq,early,clock]
  split
  · exact (inv_lt_inv₀ (hp _) (hp _)).mpr (he (Fin.lt_def.mpr (Nat.lt_succ_self _)))
  exact inv_pos.mpr (hp _)

lemma disjoint_times (hp : ∀ i, 0 < e i) (he : StrictMono e) (h : k ≤ d) :
    Wagers.DisjointTimes (early e h) (late e h) (clock e h 0) := by
  have hd := decreases hp he h
  refine ⟨fun i ↦ hd (Nat.zero_le _),?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact Or.inr (hd h')
  exact Or.inl (hd h')

end Summation

section Prices

variable {d k : ℕ} {e : Block d} {s D : ℝ} {l : Fin d}

def price (e : Block d) (n : ℕ) :=
  if hn : n ≤ d then prefixSum e hn else prefixSum e (le_refl d)

lemma price_at (e : Block d) (h : k ≤ d) : price e k = prefixSum e h := dif_pos h

lemma price_next (e : Block d) (i : Fin d) :
    price e (i.val+1) = price e i.val + e i := by
  rw [price_at _ i.isLt,price_at _ i.isLt.le,prefix_succ]

lemma price_increasing (hp : ∀ i, 0 < e i) : Monotone (price e) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases h : i < d
  · rw [price_next e ⟨i,h⟩]
    exact le_add_of_nonneg_right (hp _).le
  have ht : price e i = prefixSum e (le_refl d) := by
    rcases (Nat.le_of_not_lt h).eq_or_lt with rfl|hd
    · exact price_at _ (le_refl _)
    exact dif_neg hd.not_ge
  rw [ht,price,dif_neg (by omega)]

def bill (e : Block d) (s : ℝ) (n : ℕ) := min s (price e n)

def rankAt (D : ℝ) (n : ℕ) := min (n:ℝ) D

lemma increment (hp : ∀ i, 0 < e i) (ha : price e l.val < s)
    (hb : s ≤ price e (l.val+1)) (hd : Edge e s D l) (he : StrictMono e) (i : Fin d) :
    bill e s (i.val+1) - bill e s i.val =
      e i * (rankAt D (i.val+1)-rankAt D i.val) := by
  have h := price_increasing hp
  unfold bill rankAt
  rw [Nat.cast_add,Nat.cast_one]
  rcases lt_trichotomy i l with hi|rfl|hi
  · have h₁ := (h (show i.val+1 ≤ l.val from hi)).trans ha.le
    have h₂ : (i.val:ℝ)+1 ≤ D :=
      (show (i.val:ℝ)+1 ≤ l.val by exact_mod_cast (show i.val+1 ≤ l.val from hi)).trans hd.lower.le
    rw [min_eq_right h₁,min_eq_right ((h (Nat.le_succ _)).trans h₁),min_eq_left h₂,
      min_eq_left (by linarith only [h₂]),price_next]
    ring
  · rw [min_eq_left hb,min_eq_right ha.le,min_eq_right hd.upper,min_eq_left hd.lower.le,
      price_at _ i.isLt.le]
    have hb' := hd.balance
    rw [Past.at_index he.monotone] at hb'
    linarith only [hb']
  have h₁ := hb.trans (h (show l.val+1 ≤ i.val from hi))
  have h₂ := hd.upper.trans
    (show (l.val:ℝ)+1 ≤ i.val by exact_mod_cast (show l.val+1 ≤ i.val from hi))
  rw [min_eq_left (h₁.trans (h (Nat.le_succ _))),min_eq_left h₁,
    min_eq_right (by linarith only [h₂]),min_eq_right h₂,sub_self,sub_self,mul_zero]

end Prices

section Identity

variable {d k : ℕ} {e : Block d} {s D : ℝ} {l : Fin d}

lemma critical_sum (h : k ≤ d) (he : StrictMono e) (hp : ∀ i, 0 < e i)
    (hs : 0 < s) (ht : s < prefixSum e (le_refl d)) :
    total e h (bill e s) = min (k:ℝ) (lyapunov e s) := by
  have h₀ : bill e s 0 = 0 := by
    rw [bill,price_at e (Nat.zero_le _)]
    simp [prefixSum,hs.le]
  let D := lyapunov e s
  have hed : Edge e s D (first_hit hs ht.le).choose := by
    let H := first_hit hs ht.le
    unfold D lyapunov
    rw [dif_pos ⟨hs,ht.le⟩]
    exact edge he.monotone (hp _) H.choose_spec.1 H.choose_spec.2 ht
  have inc (i : Fin d) :=
    increment hp ((price_at e _).trans_lt (first_hit hs ht.le).choose_spec.1)
      ((first_hit hs ht.le).choose_spec.2.trans_eq (price_at e _).symm) hed he i
  have hD := (Nat.cast_nonneg (α := ℝ) _).trans hed.lower.le
  rw [by_parts e h h₀]
  have ht₀ (i : Fin k) :
      late e h i * (bill e s (i.val+1)-bill e s i.val) =
        rankAt D (i.val+1)-rankAt D i.val := by
    rw [late_eq]
    exact (congrArg ((e (Fin.castLE h i))⁻¹ * ·) (inc (Fin.castLE h i))).trans
      (inv_mul_cancel_left₀ (hp _).ne' _)
  simp_rw [ht₀]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ rankAt D (i+1)-rankAt D i),
    Finset.sum_range_sub,show rankAt D 0 = 0 from by simp [rankAt,hD],sub_zero]
  rfl

end Identity

end Nested
end
