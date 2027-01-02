import WHScaleChoice

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real Selection

lemma ex_scale (b : ℝ) : ∃ l, b ≤ scale l := by
  obtain ⟨m,hm⟩ := exists_nat_gt b
  refine ⟨m,?_⟩
  unfold scale
  linarith

namespace BMT

lemma Beurling.discrete {g : Gauge} {p : ℕ → ℝ}
    (h : ∀ l, ∃ B : ℝ, 0 < B ∧ ∀ k, p k ≤ B * g.seq (scale l) k) :
    Beurling g p := by
  intro d hd
  obtain ⟨l,hl⟩ := ex_scale d
  obtain ⟨B,hB,hB'⟩ := h l
  exact ⟨B,hB,fun k => (hB' k).trans (mul_le_mul_of_nonneg_left
    (g.seq_anti hd hl k) hB.le)⟩

/-- One nonquasianalytic witness controls the given Beurling profile.
    The same witness is strictly below *all* target steps. -/
theorem Condition.beurling {ω σ : Gauge} {C : ℝ} (h : Condition ω.F σ.F C)
    {p : ℕ → ℝ} (hp : Beurling σ p) :
    ∃ U : Weight, (∀ b : ℝ, 0 < b → Smaller U.M (ω.seq b)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ k, p k ≤ B * (2 * exp 2)^k * U.L k := by
  let A (l : ℕ) := h.target (scale_pos l)
  have hm : ∀ l k, (A l).M k = ω.seq (scale l) k :=
    fun l => h.target_M (scale_pos l)
  have ha : Nested A := by
    intro i j hij k
    rw [hm,hm]
    exact ω.seq_anti (scale_pos i) (scale_mono hij) k
  obtain ⟨U,hU,hp'⟩ := select_weight A ha (fun l => h.strict_bound (scale_pos l) hp)
  refine ⟨U,?_,hp'⟩
  intro b hb a ha'
  obtain ⟨l,hl⟩ := ex_scale b
  filter_upwards [hU l a ha'] with k hk
  rw [hm] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (ω.seq_anti hb hl k) (by positivity))

/-- A strict loss between gauges puts every source step into
    the intermediate Beurling class. -/
theorem strict_source {σ τ : Gauge}
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℝ in atTop, σ.F x ≤ c * τ.F x)
    {b : ℝ} (hb : 0 < b) : Beurling σ (τ.seq b) := by
  intro d hd
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h (b/d) (div_pos hb hd))
  let r := max T 1
  have hr : 0 < r := one_pos.trans_le (le_max_right _ _)
  let B := d * σ.F r
  have hB : 0 ≤ B := mul_nonneg hd.le (σ.nonneg _ hr)
  have hm (x : ℝ) (hx : 0 < x) : d*σ.F (1*x) ≤ B + b*τ.F x := by
    rw [one_mul]
    rcases le_or_gt x r with hx'|hx'
    · exact (mul_le_mul_of_nonneg_left (σ.mono hx hr hx') hd.le).trans
        (le_add_of_nonneg_right (mul_nonneg hb.le (τ.nonneg x hx)))
    have he := hT x ((le_max_left _ _).trans hx'.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm] at he
    exact he.trans (le_add_of_nonneg_left hB)
  refine ⟨exp B,exp_pos _,?_⟩
  intro k
  simpa using associated_scale (g := τ) (f := σ) one_pos hb hd hm k

end BMT

end MixedWhitney
