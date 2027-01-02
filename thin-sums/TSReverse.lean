import TSRows

noncomputable section
open Finset
namespace ThinSums

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform across the allowed derivatives and orders on one good piece.
    The image radius R may be zero. The strict inequality ensures that
    the final Taylor error has exponent strictly larger than one. -/
theorem reverse_on_graph (q : ℕ) (hcard : Fintype.card ι = q + 1)
    (β α B : ℝ) (hb : 0 < β) (hb' : β ≤ 1) (hp : 0 < α) (hB : 0 < B)
    (he : 1 < (1 + α) * β ^ (q + 1)) :
    ∃ δ > 0, ∃ C > 0, ∀ {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ}
      {u : E} {r : ι → ℕ} {L : ι → V →ₗ[ℝ] ℝ}
      {a R : ℝ} {x : ι → E} {v : V},
      RecoveryOn A σ u univ r L →
      (∀ i y, |L i y| ≤ B * ‖y‖) →
      (∀ i j z, |L i (A j z)| ≤ B * ‖z‖) →
      (∀ j, ‖x j‖ ≤ B * |σ (x j)| ^ β) →
      (∃ i, a = |σ (x i)|) → a < δ → 0 ≤ R → R + a ^ (β * (1+α)) ≤ 1 →
      ‖v‖ ≤ R → ‖∑ j, A j (x j) - v‖ ≤ B * a ^ (β * (1+α)) →
      a ≤ C * R ^ (β ^ q) ∧
      ‖∑ j, A j (x j) - v‖ ≤ B * C ^ (β * (1+α)) * R ^ ((1+α) * β ^ (q+1)) := by
  let d := β * (1 + α)
  let M := rowCost β (rowConstant (Fintype.card ι) B) q
  have hd : 0 < d := by unfold d; positivity
  have hC : 0 < rowConstant (Fintype.card ι) B := by unfold rowConstant; positivity
  have hm : 0 < M := rowCost_pos hC β q
  have hgain : 1 < d * β ^ q := by
    unfold d
    rw [pow_succ] at he
    linarith
  obtain ⟨δ, hδ, h⟩ := absorb_error hm hd (pow_pos hb q) hgain
  refine ⟨δ, hδ, M * 2 ^ (β ^ q), by positivity, ?_⟩
  intro A σ u r L a R x v ht hl hc hX hm' hsmall hr hs hv hT
  obtain ⟨i, hi⟩ := hm'
  have ha : 0 ≤ a := hi.symm ▸ abs_nonneg _
  have hrow := ht.row_estimate hb hB ha hr hl hc hX hv hT
  have hiq := ht.1 i (mem_univ i)
  rw [card_univ, hcard] at hiq
  have hu : a ≤ M * (R + a ^ d) ^ (β ^ q) := by
    apply le_trans hi.le
    exact hrow.propagate hb hb' hC (add_nonneg hr (Real.rpow_nonneg ha _)) hs q i
      (Nat.le_of_lt_succ hiq)
  obtain ⟨_, h1, h2⟩ := h a R ha hsmall hr hu
  refine ⟨h1, hT.trans ?_⟩
  have hpow : (1+α) * β ^ (q+1) = β ^ q * d := by
    unfold d
    rw [pow_succ]
    ring
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hB.le

end ThinSums
