import FlagTrials.Upper

/-! # Simultaneous terminal comparison and sample dependent choice -/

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

section Terminal

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def slope (d : ℕ) (R : ℝ) := (d:ℝ)^2 * (R+3)
def fixed (d : ℕ) := FlagTiles.price d 1 + (d:ℝ)^2 * log (1+d)

lemma end_price (d : ℕ) (n : ℕ) (hR : 0 < R) (hδ : 0 ≤ δ) :
    endPrice d (exp (δ*n)) (exp ((R+1)*δ*n)) ≤ fixed d + slope d R*δ*n := by
  let z := (R+3)*δ*n
  have hz : 0 ≤ z := by unfold z; positivity
  have he : exp ((R+1)*δ*n) * (d*(exp (δ*n)*exp (δ*n))) = (d:ℝ)*exp z := by
    rw [mul_left_comm,← exp_add,← exp_add]
    unfold z
    ring_nf
  have hl : 1 + (d:ℝ)*exp z ≤ (1+d)*exp z := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp hz) le_rfl
  rw [endPrice,he]
  refine (FlagTiles.price_le (le_add_of_nonneg_right (by positivity))).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) hl) (sq_nonneg (d:ℝ)))).trans_eq ?_
  rw [log_mul (by positivity) (exp_ne_zero _),log_exp]
  unfold fixed slope z
  ring

omit [Nonempty A] in
theorem endpoints (D : Record μ v T a) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x) (e : Block d) (hR : 0 < R) (hδ : 0 ≤ δ) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n,
      burden F (T^[k] x) ≤ exp (δ*n) →
      Gap (widths P v a T x k) (nominal e n) (exp ((R+1)*δ*n)) →
        surprise μ v a T x (report F (nominal e n)) k ≤
          fixed d + slope d R*δ*n + priceAt n (n+1) := by
  have h₁ := MeshCounts.together (N := fun n ↦ n+1) μ
    (fun n i t x ↦ burden F (T^[i.val] x) ≤ exp (δ*n) →
      Gap (widths P v a T x i.val) (nominal e n) (exp ((R+1)*δ*n)) →
        surprise μ v a T x (report F (nominal e n)) i.val ≤
          endPrice d (exp (δ*n)) (exp ((R+1)*δ*n)) + t)
    (fun n i t ↦ by
      simp only [Classical.not_imp]
      exact (on_endpoint D hF h i.val (nominal e n) t (exp_pos _).le
        (exp_pos _).le).trans (le_four _))
  filter_upwards [h₁] with x hx
  filter_upwards [hx] with n hn k hk hb hg
  exact (hn ⟨k,Nat.lt_succ_of_le hk⟩ hb hg).trans
    (add_le_add (end_price d n hR hδ) le_rfl)

end Terminal

section Return

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

omit [Nonempty A] in
theorem last_return (D : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x)
    (hu : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ k ≤ n, surprise μ v a T x (report F (nominal e n)) k ≤ ε*n := by
  obtain ⟨ρ,R,_,hR,hs⟩ := spread_exists he
  have hall (j : ℕ) := endpoints D hF h e hR
    (by positivity : 0 ≤ 1/((j:ℝ)+1))
  filter_upwards [small_bills ht hF,hu,ae_all_iff.mpr hall] with x hx h₀ hh
  intro ε hε
  have hc : 0 < slope d R+2 := by unfold slope; positivity
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (lt_min zero_lt_one (div_pos hε hc))
  let δ := 1/((j:ℝ)+1)
  let q := 1-δ
  have hδ : 0 < δ := by positivity
  have hq : 0 ≤ q := sub_nonneg.mpr (lt_min_iff.mp hj).1.le
  have hq' : q < 1 := sub_lt_self _ hδ
  have hb : δ*(slope d R+2) < ε := (lt_div_iff₀ hc).mp (lt_min_iff.mp hj).2
  have hq₀ := sub_pos.mpr hq'
  have ha := hx ((1-q)/2) (by positivity) _ (decay hδ)
  filter_upwards [ha,uniform h₀ hδ,hh j,free_const 2 hq₀,free_const (fixed d) hδ,
    free_price hδ] with n hn hn' hv ht' hc' hp'
  obtain ⟨k,hk,htk,hbk⟩ := visit hq hq' ht' hn
  have hg := late hs hR hk.le htk hn'
  have hv' : surprise μ v a T x (report F (nominal e n)) k ≤
      fixed d + slope d R*δ*n + priceAt n (n+1) := hv k hk.le hbk hg
  exact ⟨k,hk.le,hv'.trans (by
    linarith only [hc',hp',mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α := ℝ) n)])⟩

end Return

end FlagTrials
end
