import Ranks.Chart

/-! # A shared optimal set from the accessible ranks -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Price

variable {d : ℕ} {r r' : SharpProbe.Table (Col d)}
    {s : Spectrum d} {A B : ℝ}

def cheap (s : Spectrum d) (A B : ℝ) : Finset (Col d) :=
  Finset.univ.filter (fun j ↦ s.cost.quote A B j < 1)

lemma cheap_iff {j : Col d} : j ∈ cheap s A B ↔ s.cost.quote A B j < 1 := by
  simp [cheap]

theorem cheap_legal (ha : 0 ≤ A) (hb : A ≤ B) : Accessible (cheap s A B) := by
  constructor
  · intro a b h he
    apply cheap_iff.mpr
    have hl := cheap_iff.mp he
    unfold Spectrum.cost at hl ⊢
    rw [price_point] at hl ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (s.inc.monotone h) ha) hl
  intro x y h k he
  apply cheap_iff.mpr
  have hl := cheap_iff.mp he
  unfold Spectrum.cost at hl ⊢
  rw [price_flag] at hl ⊢
  exact lt_of_le_of_lt (sub_le_sub
    (mul_le_mul_of_nonneg_left (s.inc.monotone k) (ha.trans hb))
    (mul_le_mul_of_nonneg_left (s.inc.monotone h) (ha.trans hb))) hl

lemma trim (s : Spectrum d) (A B : ℝ) (S : Finset (Col d)) :
    gain (s.cost.quote A B) 1 S ≤ gain (s.cost.quote A B) 1 (S ∩ cheap s A B) := by
  let T := S ∩ cheap s A B
  have ht : T ⊆ S := Finset.inter_subset_left
  unfold gain
  have hn : ∑ j ∈ S \ T, (1 - s.cost.quote A B j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
    exact sub_nonpos.mpr (le_of_not_gt fun h ↦ h₂
      (Finset.mem_inter.mpr ⟨h₁,cheap_iff.mpr h⟩))
  rw [← Finset.sum_sdiff ht (f := fun j ↦ 1 - s.cost.quote A B j)]
  exact add_le_of_nonpos_left hn

def Maximizes (r : SharpProbe.Table (Col d)) (q : Col d → ℝ) (S : Finset (Col d)) :=
  Free r S ∧ ∀ T, Free r T → gain q 1 T ≤ gain q 1 S

lemma maximizes (hr : RankLaw r) {S : Finset (Col d)}
    (h : Best r (s.cost.quote A B) (cheap s A B) S) :
    Maximizes r (s.cost.quote A B) S := by
  refine ⟨h.free,fun T ht ↦ (trim s A B T).trans ?_⟩
  exact h.win 1 (fun _ ha ↦ (cheap_iff.mp ha).le) _ Finset.inter_subset_right
    (hr.subset Finset.inter_subset_left ht)

end Price

section Offers

variable {d : ℕ} {r r' : SharpProbe.Table (Col d)}
    {s : Spectrum d} {A B : ℝ}

theorem common_best (s : Spectrum d) (ha : 0 ≤ A) (hb : A ≤ B)
    (hr : RankLaw r) (hr' : RankLaw r') (hs : ∀ T, Accessible T → r T = r' T) :
    ∃ S ⊆ cheap s A B, Maximizes r (s.cost.quote A B) S ∧
      Maximizes r' (s.cost.quote A B) S := by
  obtain ⟨f,hf,hg⟩ := plan (s.remove ha hb) (cheap_legal ha hb)
  have he := hf r r' fun T _ h ↦ hs T h
  exact ⟨f r,(hg _ hr).sub,maximizes hr (hg _ hr),he.symm ▸ maximizes hr' (hg _ hr')⟩

/-- Two ranks need agree only on accessible sets. The complete
upper envelopes agree before taking the infimum. -/
lemma offers_le (s : Spectrum d) (z : Allowance)
    (hr : RankLaw r) (hr' : RankLaw r') (hs : ∀ T, Accessible T → r T = r' T) :
    offers s.cost (Free r) z ⊆ offers s.cost (Free r') z := by
  rintro u ⟨A,B,ha,hb,h⟩
  obtain ⟨S,_,h₁,h₂⟩ := common_best s ha hb hr hr' hs
  exact ⟨A,B,ha,hb,fun T ht ↦
    (add_le_add_right (h₂.2 T ht) _).trans (h S h₁.1)⟩

theorem costs_agree (s : Spectrum d) (z : Allowance)
    (hr : RankLaw r) (hr' : RankLaw r') (hs : ∀ T, Accessible T → r T = r' T) :
    value s.cost (Free r) z = value s.cost (Free r') z :=
  congrArg sInf (Set.Subset.antisymm (offers_le s z hr hr' hs)
    (offers_le s z hr' hr (fun T h ↦ (hs T h).symm)))

theorem column_value {W W' : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
    {u : Col d → W} {v : Col d → W'} (s : Spectrum d) (z : Allowance)
    (h : ∀ T, Accessible T → Columns.rk u T = Columns.rk v T) :
    value s.cost (Strong u) z = value s.cost (Strong v) z := by
  have h₁ : Strong u = Free (Columns.rk u) := funext fun T ↦ propext (strong_free u T)
  have h₂ : Strong v = Free (Columns.rk v) := funext fun T ↦ propext (strong_free v T)
  rw [h₁,h₂]
  exact costs_agree s z (Columns.linear_rank u) (Columns.linear_rank v) h

end Offers

end LocalTest.Masked.Ranks
end
