import Wagers.Segment
import Wagers.Balls

/-! # Adding the information of several observations on one ball -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Combine

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A]
variable {ι : Type*} [Fintype ι] {l r c : ι → ℝ} {R α : ℝ} [MetricSpace V]

theorem disjoint (D : Record μ v T a) (hm : Measurable M)
    (h : DisjointTimes l r R) (hS : ∀ i, Segment μ T v a M Z (l i) (r i) (c i))
    (ha : 0 < α) (hc : α < ∑ i, (r i-l i)*c i)
    (κ : Kernel Y V) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id α (Z x) := by
  unfold Segment at hS
  choose F hF hf h₀ using hS
  have hd := fair_combine h hF hf
  refine payment_bound (N := size R) D hm (fun n t ↦ (hd n t).1)
    (fun n t ↦ (hd n t).2) ha hc ?_ κ
  filter_upwards [ae_all_iff.mpr h₀] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  intro z hz
  let X := fun t ↦ ((v (T^[t] x),proposal v a T M x z t),a (T^[t] x))
  unfold paid
  simp only [zero_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  rw [sum_combine h F n X,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hn i z hz

end Combine

section Margins

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {ι : Type*} [Fintype ι] {l r c : ι → ℝ} {R : ℝ}

lemma below_target {S : ℝ≥0∞} {s δ : ℝ} (hs : ENNReal.ofReal s ≤ S) (hd : 0 < δ) :
    Below (s-δ) S := by
  by_cases hS : S = ∞
  · exact Or.inl hS
  right
  have h := ENNReal.toReal_mono hS hs
  rw [ENNReal.toReal_ofReal'] at h
  exact (sub_lt_self _ hd).trans_le ((le_max_left _ _).trans h)

lemma margin {w c : ι → ℝ} {a : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : a < ∑ i, w i*c i) :
    ∃ δ : ℝ, 0 < δ ∧ a < ∑ i, w i*(c i-δ) := by
  let S := ∑ i, w i
  let b := ∑ i, w i*c i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ hw _
  have hb : a < b := ha
  let δ := (b-a)/(S+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by positivity)
  have he : (S+1)*δ = b-a := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  change a < b - S*δ
  linarith only [hd,he]

lemma lower_limit {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MetricSpace V]
    {μ : Measure Ω} {ρ : Ω → Measure V} {Z : Ω → V} {d : ℝ} (hd : 0 < d)
    (h : ∀ α : ℝ, 0 < α → α < d → ∀ᵐ x ∂μ, Mesh.Lower (ρ x) id α (Z x)) :
    ∀ᵐ x ∂μ, Mesh.Lower (ρ x) id d (Z x) := by
  have hh (j : ℚ) : ∀ᵐ x ∂μ, 0 < (j:ℝ) → (j:ℝ) < d → Mesh.Lower (ρ x) id (j:ℝ) (Z x) := by
    by_cases hc : 0 < (j:ℝ) ∧ (j:ℝ) < d
    · exact (h _ hc.1 hc.2).mono fun _ hi _ _ ↦ hi
    exact ae_of_all _ fun _ h₁ h₂ ↦ (hc ⟨h₁,h₂⟩).elim
  filter_upwards [ae_all_iff.mpr hh] with x hx
  intro s hs
  obtain ⟨j,h₁,h₂⟩ := exists_rat_btwn (max_lt hd hs)
  exact hx j (lt_of_le_of_lt (le_max_left _ _) h₁) h₂ s
    (lt_of_le_of_lt (le_max_right _ _) h₁)

end Margins

section Weighted

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A]
variable {ι : Type*} [Fintype ι] {l r c : ι → ℝ} {R α : ℝ} [MetricSpace V]
variable {B : ι → Type*} [∀ i, MetricSpace (B i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, BorelSpace (B i)] [∀ i, SecondCountableTopology (B i)]
    {proj : ∀ i, V → B i} {U : ∀ i, Ω → B i}

/-- Each interval may read a different observation. The same ball of
initial proposals pays for the sum of all the contributions. -/
theorem weighted (D : Record μ v T a) (ht : Ergodic T μ) (hm : Measurable M)
    (hd : DisjointTimes l r R) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, l i < r i)
    (hu : ∀ i, Measurable (U i)) (hp : ∀ i, Measurable (proj i))
    (h : ∀ i, Tracks μ T v a M Z (proj i) (U i) (r i))
    (hc : ∀ i, ENNReal.ofReal (c i) ≤ channel μ v (U i) a (posterior μ v a))
    (hpos : 0 < ∑ i, (r i-l i)*c i)
    (κ : Kernel Y V) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (∑ i, (r i-l i)*c i) (Z x) := by
  apply lower_limit (ρ := fun x ↦ κ (v x)) hpos
  intro α ha hs
  obtain ⟨δ,hδ,hδ'⟩ := margin (w := fun i ↦ r i-l i) (c := c)
    (fun i ↦ (sub_pos.mpr (hr i)).le) hs
  exact disjoint D hm hd (c := fun i ↦ c i-δ)
    (fun i ↦ segment D.observable D.letter ht (hu i) (hp i) (h i) (hl i) (hr i)
      (below_target (hc i) hδ)) ha hδ' κ

end Weighted

end Wagers
end
