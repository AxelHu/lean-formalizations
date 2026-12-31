import Recognition.Selection

/-! # One choice of the scales for all tolerances -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Room

open Radial

variable {i d : ℕ} {τ γ θ b : ℝ}

lemma equal_grow (τ : ℝ) (i : ℕ) : ((2:ℝ)^τ)^i = grow τ i := by
  rw [grow,Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]

lemma subdivision (i : ℕ) : (subdivide i:ℝ)^2 ≤ 4*(2:ℝ)^i := by
  have hg : 1 ≤ grow (1/2) i :=
    Real.one_le_rpow (by norm_num) (by positivity : (0:ℝ) ≤ 1/2*i)
  have h₀ : (subdivide i:ℝ) ≤ 2*grow (1/2) i :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hg)).le.trans (by linarith)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 2).trans_eq
  rw [mul_pow,grow,← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),
    show (1/2*(i:ℝ))*(↑(2:ℕ):ℝ) = i by push_cast; ring,Real.rpow_natCast]
  norm_num

lemma room (hx : 4 ≤ grow τ i) (hn : (grow τ i)^7 ≤ (subdivide i:ℝ)) :
    16*grow τ i*subdivide i ≤ (2:ℝ)^i := by
  have ha : (4:ℝ)^6 ≤ grow τ i ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
  have hb : 64*grow τ i ≤ (subdivide i:ℝ) := by
    apply le_trans _ hn
    rw [show (grow τ i)^7 = (grow τ i)^6 * grow τ i by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (subdivide i)),
    subdivision i]

lemma margin (ht : 0 < τ) (hb : 0 < b) (hb' : b < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ τ ∧ ∀ i : ℕ, b^i ≤ tiny γ i := by
  have hl := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  let γ := min τ (-Real.log b / Real.log 2)
  refine ⟨γ,lt_min ht (div_pos (neg_pos.mpr (Real.log_neg hb hb')) hl),min_le_left _ _,?_⟩
  intro i
  have hu : γ * Real.log 2 ≤ -Real.log b := (le_div_iff₀ hl).mp (min_le_right ..)
  rw [← Real.log_le_log_iff (pow_pos hb _) (tiny_pos _ _),Real.log_pow,tiny,
    Real.log_rpow (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) i)]

end Room

section Costs

open Displacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B Δ Q : ℝ} {N R : ℕ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c M h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ γ : ℝ}
    {f : J → E} {b : Z → J} {η : Measure (Block d)}
    {T : Set ((W × V × Z) × Ω)}
    [NeZero d] [IsProbabilityMeasure η] {U : Set (J × Block d)}
    {a' b' : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma relax {D : ℕ} (h : Tests m l o D Q X Y B N K c t) (he : t ≤ δ) :
    Tests m l o D Q X Y B N K c δ := by
  obtain ⟨R,f,u,σ,hσ,hb,hf,hr,hg⟩ := h
  refine ⟨R,f,u,σ,hσ,hb,hf,hr,?_⟩
  intro Δ hd F
  obtain ⟨hn,ha⟩ := hg Δ hd F
  refine ⟨fun h ↦ Most.relax (hn h) he,?_⟩
  intro h h'
  apply (Most.relax (ha h h') he).imp
  rintro w ⟨hw,hu⟩
  refine ⟨hw,(hu.relax he).imp ?_⟩
  rintro a ⟨hm,hv⟩
  exact ⟨hm,hv.relax he⟩

open Radial

lemma scale_decision (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ η)
    (hm : Measurable l.B) (hx : 1 ≤ grow τ i)
    (ht : 0 < θ) (hu : θ ≤ 1/4) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (hd : 0 < Δ) (hq : 0 < Q) (hdef : Deficit η θ (subdivide i))
    (hs : Tests m l o d Q (grow τ i) Y B (subdivide i) K c t)
    (he : t ≤ tiny γ i)
    (hp : ∀ r : ℝ, 0 < r → (setting τ γ i 1 (price φ K) r).Valid ∧
      tiny γ i + (tiny γ i + (setting τ γ i 1 (price φ K) r).charge d 1 θ) ≤ 6 * tiny γ i)
    (ha : a' ≤ c*θ/d-tiny γ i) :
    Decision φ m l o Δ (grow τ i) Y B a' (7*tiny γ i) := by
  have hn : 0 < subdivide i := Nat.ceil_pos.mpr (grow_pos _ _)
  have hr : 0 < radius Δ Q (subdivide i) := div_pos (mul_pos hd hq) (by positivity)
  obtain ⟨hv,hh⟩ := hp _ hr
  have hb : tiny γ i + (tiny γ i + (tiny γ i +
      (setting τ γ i 1 (price φ K) (radius Δ Q (subdivide i))).charge d 1 θ)) ≤ 7*tiny γ i :=
    by linarith only [hh]
  exact decide_at (Q := Q) (N := subdivide i) (K := K) (X := grow τ i) (δ := tiny γ i)
    (θ := θ) (c := c) hφ hz hm hx ht hu hk hc hd hdef (relax hs he) hv ha hb

end Costs

section Timing

open Displacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B Δ Q : ℝ} {N R : ℕ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c M h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ γ : ℝ}
    {f : J → E} {b : Z → J} {η : Measure (Block d)}
    {T : Set ((W × V × Z) × Ω)}
    [NeZero d] [IsProbabilityMeasure η] {U : Set (J × Block d)}
    {a' b' : ℝ}

open Radial

def Choices (φ : E ≃L[ℝ] Block d) (m : Paired.Action p μ z n) (B τ : ℝ) :=
  ∃ (k j L : ℕ) (a γ : ℝ), 0 < a ∧ a ≤ 1 ∧ 0 < γ ∧
    ∀ᶠ i : ℕ in atTop, ∀ Δ : ℝ, 0 < Δ →
      Decision φ (word m (k*i)) (word m (j*i)) (word m (L*i)) Δ
        (grow τ i) ((2:ℝ)^i) B a (7*tiny γ i)

theorem choices (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ η)
    (hm : Coeff m s) (hs : 0 < s)
    (ht : 0 < θ) (hu : θ ≤ 1/4) (hτ : 0 < τ) (h : τ * (5*d+10) ≤ θ/2)
    (hdef : ∀ᶠ N : ℕ in atTop, Deficit η θ N)
    (hp : Program m d drift τ B) : Choices φ m B τ := by
  obtain ⟨k,j,L,K,c,b,_,_,_,hk,hc,hb,hb',hv⟩ := hp
  obtain ⟨γ,hg,hg',he⟩ := margin hτ hb hb'
  let a := min 1 (c*θ/d/2)
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨k,j,L,a,γ,ha,min_le_left ..,hg,?_⟩
  have hh := setting_bounds ht hu (price_nn φ hk.le) hτ hg' h
  filter_upwards [hv,hh,large_grid.eventually hdef,
    (grow_tendsto hτ).eventually (eventually_ge_atTop 4),
    large_grid.eventually (eventually_gt_atTop 1),
    (tiny_tendsto hg).eventually (ge_mem_nhds ha)] with i hi hu' hf hx hn he'
  have hp' := hi (subdivide i) (Nat.zero_lt_of_lt hn) (by
    rw [equal_grow]
    exact room hx (valid_spacing ht hu h hx))
  rw [equal_grow] at hp'
  intro Δ hΔ
  have hv' : a ≤ c*θ/d-tiny γ i := by
    linarith only [he',show a ≤ c*θ/d/2 from min_le_right ..]
  exact scale_decision (m := word m (k*i)) (l := word m (j*i)) (o := word m (L*i))
    (i := i) (τ := τ) (γ := γ) (θ := θ) (K := K) (c := c)
    (Q := predicted drift k j L i) (t := b^i)
    hφ hz (word_coeff hm hs _).mB (by linarith) ht hu hk.le hc.le hΔ
    (predicted_pos ..) hf hp' (he i) (hu' 1) hv'

end Timing

end Recognition
end
