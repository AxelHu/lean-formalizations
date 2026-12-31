import CappedSpeed

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

namespace Schedule
open scoped Classical
variable {γ l u : ℝ} {f g : ℕ → ℝ}

theorem near {v : ℕ → ℝ} {x ε : ℝ} (h : Tendsto v atTop (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ n in atTop, x - ε ≤ v n ∧ v n ≤ x + ε := by
  filter_upwards [h.eventually (lt_mem_nhds (sub_lt_self x he)),
    h.eventually (gt_mem_nhds (lt_add_of_pos_right x he))] with n hlo hhi
  exact ⟨hlo.le,hhi.le⟩

theorem even_blocks (hg : 1 ≤ γ) (g : ℕ → ℝ)
    (hl : Tendsto (fun n => cap γ n (f n)) atTop (𝓝 l)) :
    (path hg f g).LongBlocks l := by
  intro ε he N
  obtain ⟨K,hK⟩ := eventually_atTop.mp (near hl he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dominates (γ := γ) he)
  let j := K + M + N
  have hj := large (2*j)
  have hd := next (2*j)
  refine ⟨start (2*j), start (2*j+1), by omega, hd.le,
    (spent hg f g _).trans (hM _ (by omega)), ?_⟩
  intro i hi hi'
  have h : first i := ⟨j,hi,hi'⟩
  rw [step_speed, choice, if_pos h]
  exact hK i (by omega)

theorem odd_blocks (hg : 1 ≤ γ) (f : ℕ → ℝ)
    (hu : Tendsto (fun n => cap γ n (g n)) atTop (𝓝 u)) :
    (path hg f g).LongBlocks u := by
  intro ε he N
  obtain ⟨K,hK⟩ := eventually_atTop.mp (near hu he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dominates (γ := γ) he)
  let j := K + M + N
  have hj := large (2*j+1)
  have hd : start (2*j+1) < start (2*j+2) := next (2*j+1)
  refine ⟨start (2*j+1), start (2*j+2), by omega, hd.le,
    (spent hg f g _).trans (hM _ (by omega)), ?_⟩
  intro i hi hi'
  rw [step_speed, choice, if_neg (second hi hi')]
  exact hK i (by omega)

theorem all_steps (hg : 1 ≤ γ)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1 / γ)
    (hf : Tendsto f atTop (𝓝 l)) (hh : Tendsto g atTop (𝓝 u))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, l - ε ≤ (path hg f g).speed n ∧ (path hg f g).speed n ≤ u + ε := by
  filter_upwards [near (converges hl (hlu.trans hu) hf) he,
    near (converges (hl.trans hlu) hu hh) he] with n hn hn'
  rw [step_speed, choice]
  split <;> constructor <;> linarith [hn.1,hn.2,hn'.1,hn'.2]

theorem selection (hg : 1 ≤ γ)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1 / γ)
    (hf : Tendsto f atTop (𝓝 l)) (hh : Tendsto g atTop (𝓝 u)) :
    Endpoints (path hg f g).fraction l u := by
  have hp : 0 < γ := by linarith
  exact (path hg f g).ends hl hlu (hu.trans ((div_le_one hp).mpr hg))
    (all_steps hg hl hlu hu hf hh)
    (even_blocks hg _ (converges hl (hlu.trans hu) hf))
    (odd_blocks hg _ (converges (hl.trans hlu) hu hh))

theorem growth (hg : 1 ≤ γ) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1 / γ)
    (hr : u * d ≤ a) (hf : Tendsto f atTop (𝓝 l)) (hh : Tendsto g atTop (𝓝 u))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, d - ε ≤ a * (path hg f g).slope n := by
  by_cases h : d ≤ ε
  · exact Eventually.of_forall fun n => (sub_nonpos.mpr h).trans
      (mul_nonneg ha.le ((path hg f g).slope_pos n).le)
  let δ := a * ε / d^2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [all_steps hg hl hlu hu hf hh δ hδ] with n hn
  have hp := (path hg f g).slope_pos n
  have h₁ := mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ d-ε by linarith)
  have h₂ : (u + δ) * (d-ε) ≤ a := by
    have h₄ := (le_div_iff₀ hd).mpr hr
    refine (mul_le_mul_of_nonneg_right (add_le_add h₄ (le_refl δ))
      (show 0 ≤ d-ε by linarith)).trans ?_
    unfold δ
    field_simp
    nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
  have h₃ := h₁.trans h₂
  rw [Depth.speed, one_div, inv_mul_le_iff₀ hp] at h₃
  simpa only [mul_comm _ a] using h₃
end Schedule
end FlagRecovery.Smooth
