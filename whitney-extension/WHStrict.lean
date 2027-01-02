import WHCommon
import WHBeurling

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real Selection
namespace BMT

/-- A single target weight, a single exponential loss and separate
    multiplicative constants for a countable family of profiles. -/
theorem Condition.family {ω σ : Gauge} {C : ℝ} (h : Condition ω.F σ.F C)
    {p : ℕ → ℕ → ℝ} (hp : ∀ m, Beurling σ (p m)) :
    ∃ U : Weight, (∀ b : ℝ, 0 < b → Smaller U.M (ω.seq b)) ∧
      ∀ m, ∃ B : ℝ, 0 < B ∧ ∀ k, p m k ≤ B * (2 * exp 2)^k * U.L k := by
  let q (l : ℕ) := σ.seq (scale l)
  have hq : ∀ l k, 0 ≤ q l k := fun _ _ => (σ.seq_pos _ _).le
  obtain ⟨P,hP,hQ⟩ := interpolate hq (fun m l => hp m (scale l) (scale_pos l))
  obtain ⟨U,hU,c,hc,hc'⟩ := h.beurling (Beurling.discrete (p := P) hQ)
  refine ⟨U,hU,?_⟩
  intro m
  obtain ⟨d,hd,hd'⟩ := hP m
  refine ⟨d*c,mul_pos hd hc,?_⟩
  intro k
  apply (hd' k).trans
  rw [mul_assoc d, mul_assoc d]
  exact mul_le_mul_of_nonneg_left (hc' k) hd.le

/-- The common profile choice for the continuous linear operator.
    The quantifiers put U before *both* real step parameters. -/
theorem Condition.strict {ω σ τ : Gauge} {C : ℝ} (h : Condition ω.F σ.F C)
    (hστ : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℝ in atTop, σ.F x ≤ c * τ.F x) :
    ∃ U : Weight, (∀ b : ℝ, 0 < b → Smaller U.M (ω.seq b)) ∧
      ∀ d : ℝ, 0 < d → ∃ B : ℝ, 0 < B ∧
        ∀ k, τ.seq d k ≤ B * (2 * exp 2)^k * U.L k := by
  let p (m : ℕ) := τ.seq (1 / scale m)
  have hp : ∀ m, Beurling σ (p m) :=
    fun m => strict_source hστ (one_div_pos.mpr (scale_pos m))
  obtain ⟨U,hU,hp'⟩ := h.family hp
  refine ⟨U,hU,?_⟩
  intro d hd
  obtain ⟨l,hl⟩ := ex_scale (1/d)
  have hd' : 1/scale l ≤ d := by
    rwa [div_le_iff₀ (scale_pos l), mul_comm, ← div_le_iff₀ hd]
  obtain ⟨B,hB,h⟩ := hp' l
  exact ⟨B,hB,fun k => (τ.seq_anti (one_div_pos.mpr (scale_pos l)) hd' k).trans (h k)⟩

end BMT

end MixedWhitney
