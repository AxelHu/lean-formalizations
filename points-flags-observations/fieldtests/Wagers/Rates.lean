import Wagers.Joint

/-! # Passing to the limiting observation times -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Rates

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

/-- All right endpoints are allowed as limits. A common fractional
shortening keeps the periods disjoint. -/
theorem at_rates (D : Record μ v T a) (ht : Ergodic T μ) (hm : Measurable M)
    (hd : DisjointTimes l r R) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, l i < r i)
    (hu : ∀ i, Measurable (U i)) (hp : ∀ i, Measurable (proj i))
    (h : ∀ i, ∀ q, 0 < q → q < r i → Tracks μ T v a M Z (proj i) (U i) q)
    (hc : ∀ i, ENNReal.ofReal (c i) ≤ channel μ v (U i) a (posterior μ v a))
    (hpos : 0 < ∑ i, (r i-l i)*c i)
    (κ : Kernel Y V) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (∑ i, (r i-l i)*c i) (Z x) := by
  let b := ∑ i, (r i-l i)*c i
  have hb : 0 < b := hpos
  apply lower_limit (ρ := fun x ↦ κ (v x)) hpos
  intro α ha hs
  obtain ⟨δ,hδ,h₁⟩ := exists_between ((div_lt_one hb).mpr hs)
  have hδ' := (div_pos ha hb).trans hδ
  let l' := fun i ↦ δ*l i
  let r' := fun i ↦ δ*r i
  have h₀ : DisjointTimes l' r' (δ*R) :=
    ⟨fun i ↦ mul_le_mul_of_nonneg_left (hd.last i) hδ'.le,fun i j hij ↦
      (hd.apart i j hij).imp (fun h ↦ mul_le_mul_of_nonneg_left h hδ'.le)
        (fun h ↦ mul_le_mul_of_nonneg_left h hδ'.le)⟩
  have hl' (i) : 0 ≤ l' i := mul_nonneg hδ'.le (hl i)
  have hr' (i) : l' i < r' i := mul_lt_mul_of_pos_left (hr i) hδ'
  have hu' (i) : r' i < r i := mul_lt_of_lt_one_left (lt_of_le_of_lt (hl i) (hr i)) h₁
  have hsum : α < ∑ i, (r' i-l' i)*c i := by
    have he : (∑ i, (r' i-l' i)*c i) = δ*b := by
      simp only [b,l',r',Finset.mul_sum,← mul_sub,mul_assoc]
    rw [he]
    exact (div_lt_iff₀ hb).mp hδ
  have hw := weighted D ht hm h₀ hl' hr' hu hp
    (fun i ↦ h i _ (lt_of_le_of_lt (hl' i) (hr' i)) (hu' i)) hc (ha.trans hsum) κ
  exact hw.mono fun _ hx s hs ↦ hx s (hs.trans hsum)

end Rates

end Wagers
end
