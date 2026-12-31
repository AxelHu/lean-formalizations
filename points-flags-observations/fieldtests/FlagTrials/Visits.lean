import FlagTrials.Trials

/-! # Endpoint charges and return without an endpoint moment -/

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

section Burden

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

def burden (F : Ω → Frame d) (x : Ω) :=
  ‖picture (F x)‖ + ‖picture (F x)⁻¹‖

lemma burden_m (hF : BorelFrame F) : Measurable (burden F) :=
  (observe_m hF).norm.add (observe_m hF.inverse).norm

omit [MeasurableSpace Ω] in
lemma burden_nn (F : Ω → Frame d) (x : Ω) : 0 ≤ burden F x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma bound_view (X : Frame d) : FlagTiles.Bound X ‖picture X‖ := by
  intro i j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (picture X i) j).trans (norm_le_pi_norm (picture X) i)

omit [MeasurableSpace Ω] in
lemma burden_bound (F : Ω → Frame d) (x : Ω) : FlagTiles.Bound (F x) (burden F x) :=
  (bound_view _).mono (le_add_of_nonneg_right (norm_nonneg _))

omit [MeasurableSpace Ω] in
lemma burden_inv (F : Ω → Frame d) (x : Ω) : FlagTiles.Bound (F x)⁻¹ (burden F x) :=
  (bound_view _).mono (le_add_of_nonneg_left (norm_nonneg _))

def bill (F : Ω → Frame d) (T : Ω → Ω) (x : Ω) (c : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, min 1 (c * burden F (T^[i] x))

lemma small_bills [IsProbabilityMeasure μ] (ht : Ergodic T μ) (hF : BorelFrame F) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
      ∀ᶠ n in atTop, bill F T x (w n) n ≤ ε*n := by
  have h (k : ℕ) := Nested.attenuate ht (burden_m hF) (burden_nn F)
    (zero_le_one' ℝ) (by positivity : 0 < 1/((k:ℝ)+1))
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro ε hε w hw
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx k w hw] with n hn
  simp only [Wagers.size,one_mul,Nat.floor_natCast] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))

lemma decay (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ exp (-(c*n))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

end Burden

section Segments

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

open Finset

lemma truncate_tail {u b : ℕ → ℝ} (hk : k ≤ n) (hu : ∀ i, u i ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i < k, u i ≤ b i) :
    ∑ i ∈ range n, u i ≤ ∑ i ∈ range n, b i + ((n:ℝ)-k) := by
  have h₀ : (∑ i ∈ range k, u i) ≤ ∑ i ∈ range n, b i :=
    (sum_le_sum (fun i hi ↦ h _ (mem_range.mp hi))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ ↦ hb i)
  have h₁ : ∑ i ∈ range (n-k), u (k+i) ≤ ((n:ℝ)-k) := by
    refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) (fun _ _ ↦ hu _)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub hk]
  convert add_le_add h₀ h₁ using 1
  rw [← sum_range_add,Nat.add_sub_of_le hk]

lemma segment_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    Wagers.size q n ≤ n ∧ ((Wagers.size q n):ℝ) ≤ q*n ∧
      (n:ℝ) - Wagers.size q n ≤ (1-q)*n+1 := by
  have ht := Nat.floor_le (show 0 ≤ q*n by positivity)
  refine ⟨?_,ht,?_⟩
  · exact_mod_cast ht.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hq')
  unfold Wagers.size
  linarith only [Nat.lt_floor_add_one (q*n)]

omit [MeasurableSpace Ω] in
lemma visit {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hn : 2 < (1-q)*n)
    (h : bill F T x (exp (-(δ*n))) n ≤ ((1-q)/2)*n) :
    ∃ k < n, q*n ≤ (k:ℝ) ∧ burden F (T^[k] x) ≤ exp (δ*n) := by
  let k := Wagers.size q n
  let u := fun i ↦ min 1 (exp (-(δ*n)) * burden F (T^[i] x))
  have hu (i) : 0 ≤ u i := le_min zero_le_one (mul_nonneg (exp_pos _).le (burden_nn _ _))
  have hk : k ≤ n := (segment_le hq hq'.le n).1
  by_contra! bad
  have h₀ : (n:ℝ) - k - 1 ≤ ∑ i ∈ range n, u i := by
    by_cases he : k = n
    · rw [he,sub_self]
      exact le_trans (by norm_num : (0:ℝ)-1 ≤ 0) (sum_nonneg fun i _ ↦ hu i)
    have hk' : k+1 ≤ n := by omega
    have h₁ : ∑ i ∈ range (n-(k+1)), (1:ℝ) ≤ ∑ i ∈ range (n-(k+1)), u (k+1+i) := by
      refine sum_le_sum fun i hi ↦ le_min le_rfl ?_
      have ht := Nat.lt_floor_add_one (q*n)
      have hb := bad (k+1+i) (by have := mem_range.mp hi;omega) (by
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
        exact ht.le.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      rw [exp_neg,← div_eq_inv_mul]
      exact (one_le_div (exp_pos _)).mpr hb.le
    rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub hk',Nat.cast_add,Nat.cast_one,
      ← sub_sub] at h₁
    refine h₁.trans ?_
    have hh := le_add_of_nonneg_left (a := ∑ i ∈ range (n-(k+1)), u (k+1+i))
      (sum_nonneg (s := range (k+1)) fun i _ ↦ hu i)
    rwa [← sum_range_add,Nat.add_sub_of_le hk'] at hh
  have h₁ : ((k:ℕ):ℝ) ≤ q*n := (segment_le hq hq'.le n).2.1
  change ∑ i ∈ range n, u i ≤ _ at h
  linarith only [h₀,h,h₁,hn]

end Segments

end FlagTrials
end
