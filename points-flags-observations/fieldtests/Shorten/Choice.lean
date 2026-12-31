import Triangles.Recovery

/-! # Choosing a deterministic index from a terminal window -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Lengths

variable {δ : ℝ} {n m : ℕ}

def lengths (δ : ℝ) (n : ℕ) :=
  Finset.Ico ⌊(1-δ/2)*(n:ℝ)⌋₊ n

lemma many (hd : 0 < δ) (hu : δ < 1) (hn : 0 < n) :
    (lengths δ n).Nonempty ∧ δ/2*n ≤ ((lengths δ n).card : ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Nat.floor_le (mul_nonneg
    (by linarith only [hu] : 0 ≤ 1-δ/2) hp.le)
  have hk : ⌊(1-δ/2)*(n:ℝ)⌋₊ < n := by
    have he : (⌊(1-δ/2)*(n:ℝ)⌋₊:ℝ) < n := by
      linarith only [hl,mul_pos hd hp]
    exact_mod_cast he
  refine ⟨⟨_,Finset.mem_Ico.mpr ⟨le_refl _,hk⟩⟩,?_⟩
  rw [lengths,Nat.card_Ico,Nat.cast_sub hk.le]
  linarith only [hl]

lemma close (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ m ∈ lengths δ n, (1-δ)*n ≤ (m:ℝ) ∧ m < n := by
  have ht : Tendsto (fun n : ℕ ↦ δ/2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hd)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  intro m hm
  obtain ⟨hs,hl⟩ := Finset.mem_Ico.mp hm
  refine ⟨?_,hl⟩
  have hs' := Nat.cast_le (α := ℝ) |>.mpr hs
  have hf := Nat.lt_floor_add_one ((1-δ/2)*(n:ℝ))
  linarith only [hn,hs',hf]

lemma subset (δ : ℝ) (n : ℕ) : lengths δ n ⊆ Finset.range n :=
  fun _ h ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp h).2

end Lengths

section Optimum

variable {δ : ℝ} {n m : ℕ}

lemma cheapest (u : ℕ → ℝ) (hd : 0 < δ) (hu : δ < 1) :
    ∃ M : ℕ → ℕ, (∀ n, M n ≤ n) ∧ Tendsto M atTop atTop ∧
      (∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ)) ∧
      ∀ᶠ n in atTop, ∀ m ∈ lengths δ n, u (M n) ≤ u m := by
  have h (n : ℕ) : ∃ m, m ≤ n ∧
      (0 < n → m ∈ lengths δ n ∧ ∀ i ∈ lengths δ n, u m ≤ u i) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨0,le_rfl,fun hh ↦ (Nat.lt_irrefl _ hh).elim⟩
    obtain ⟨m,hm,hb⟩ := Finset.exists_min_image _ u (many hd hu hn).1
    exact ⟨m,(Finset.mem_Ico.mp hm).2.le,fun _ ↦ ⟨hm,hb⟩⟩
  choose M hm using h
  have hv : ∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ) := by
    filter_upwards [close hd,eventually_gt_atTop 0] with n hc hn
    exact (hc _ ((hm n).2 hn).1).1
  refine ⟨M,fun n ↦ (hm n).1,?_,hv,?_⟩
  · have ht : Tendsto (fun n : ℕ ↦ (1-δ)*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hu)
    apply Filter.tendsto_atTop.2
    intro j
    filter_upwards [hv,ht.eventually (eventually_ge_atTop (j:ℝ))] with n h₁ h₂
    exact_mod_cast h₂.trans h₁
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ((hm n).2 hn).2

lemma minimum_bound (hd : 0 < δ) (hu : δ < 1) (hn : 0 < n) (u : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ u i) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ lengths δ n, r ≤ u i) :
    r ≤ ((∑ i ∈ Finset.range n, u i) / n) / (δ/2) := by
  rw [le_div_iff₀ (half_pos hd),le_div_iff₀ (by positivity : (0:ℝ) < n),mul_assoc]
  calc
    _ ≤ r * ((lengths δ n).card : ℝ) := mul_le_mul_of_nonneg_left (many hd hu hn).2 hr
    _ = ∑ _ ∈ lengths δ n, r := by simp [mul_comm]
    _ ≤ ∑ i ∈ lengths δ n, u i := Finset.sum_le_sum h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset δ n) fun i _ _ ↦ hp i

end Optimum

section Diagonal

variable {δ : ℝ} {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ}

/-- The averages need only converge separately for each fixed cutoff. -/
theorem diagonal (hp : ∀ j m, 0 ≤ u j m) (hmono : ∀ j k m, j ≤ k → u k m ≤ u j m)
    (hav : ∀ j, Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, u j m) / n)
      atTop (𝓝 (a j))) (ha : Tendsto a atTop (𝓝 0)) (hd : 0 < δ) (hu : δ < 1) :
    ∃ M : ℕ → ℕ, (∀ n, M n ≤ n) ∧ Tendsto M atTop atTop ∧
      (∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ)) ∧
      Tendsto (fun n ↦ u (M n) (M n)) atTop (𝓝 0) := by
  obtain ⟨M,hm,ht,hc,hl⟩ := cheapest (fun n ↦ u n n) hd hu
  refine ⟨M,hm,ht,hc,tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall
    (fun n ↦ hb.trans_le (hp _ _)),?_⟩⟩
  intro b hb
  have ha' := ha.div_const (δ/2)
  rw [zero_div] at ha'
  obtain ⟨j,hj⟩ := (ha'.eventually (gt_mem_nhds hb)).exists
  have hN : Tendsto (fun n : ℕ ↦ (1-δ)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hu)
  filter_upwards [hl,close hd,hN.eventually (eventually_ge_atTop (j:ℝ)),
    ((hav j).div_const (δ/2)).eventually (gt_mem_nhds hj),eventually_gt_atTop 0]
    with n hn hw h₁ h₂ h₃
  refine lt_of_le_of_lt (minimum_bound hd hu h₃ (u j) (hp j) (hp _ _) ?_) h₂
  intro m h
  have hjm : j ≤ m := by exact_mod_cast h₁.trans (hw m h).1
  exact (hn _ h).trans (hmono _ _ _ hjm)

end Diagonal

end Shorten
end
