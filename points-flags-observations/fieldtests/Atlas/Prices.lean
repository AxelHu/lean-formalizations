import Atlas.Counting
import Coded.Lists
import Masked.Precision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The cost of a random reference matrix -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Fibre

variable {I W Ω Y : Type*} [Fintype I] [DecidableEq I]
    {S : Set W} {X : W → Basis I} {a : ℝ}

/-- A reference is allowed to vary with the observation and a tuple of
integer exponents. Only the size of this tuple and the relative matrices
are charged. -/
structure Invoice (y : Ω → Y) (X : Ω → Basis I) (U : Set Ω) (a : ℝ) (f : Ω → ℝ) : Prop where
  floor : ∀ w ∈ U, 2 ≤ exp (f w)
  base : ∀ w ∈ U, a ≤ exp (f w)
  dim : ∀ w ∈ U, compare I ≤ exp (f w)
  fit : ∃ (t : Ω → I → ℤ) (z : Y → (I → ℤ) → Basis I),
    ∀ w ∈ U, (∀ i, |(t w i : ℝ)| ≤ exp (f w)) ∧ Fits (exp (f w)) (z (y w) (t w)) (X w)

theorem Survey.packed (r : Survey X S a) (ha : 1 ≤ a) (p : Ω → W)
    {y : Ω → Y} {U : Set Ω} {f : Ω → ℝ} (hp : ∀ w ∈ U, p w ∈ S)
    (h : Invoice y (X ∘ p) U a f) :
    ListCost.Packed U y (r.report ∘ p) (fun w => price I * f w) := by
  classical
  obtain ⟨t,z,hz⟩ := h.fit
  intro c i
  let b := (i+1:ℝ)/price I
  have hq := price_pos I
  let V := {w | w ∈ U ∧ y w = c ∧ price I * f w < (i:ℝ)+1}
  have he (w : Ω) (hw : w ∈ V) : exp (f w) ≤ exp b :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hw.2.2.le))
  by_cases hv : V.Nonempty
  · obtain ⟨w₀,hw₀⟩ := hv
    have h₂ := (h.floor w₀ hw₀.1).trans (he w₀ hw₀)
    obtain ⟨F,hF,hk⟩ := r.count ha h₂ ((h.base w₀ hw₀.1).trans (he w₀ hw₀))
      ((h.dim w₀ hw₀.1).trans (he w₀ hw₀)) p t (z c) V
      (fun w hw => hp w hw.1) (fun w hw j => ((hz w hw.1).1 j).trans (he w hw)) (by
        intro w hw
        rw [← hw.2.1]
        exact (hz w hw.1).2.weaken (he w hw))
    refine ⟨F,?_,fun w hw hc hf => hk w ⟨hw,hc,hf⟩⟩
    refine (hF.trans (cost (by unfold b; positivity) h₂)).trans_eq ?_
    rw [show price I * b = i+1 from mul_div_cancel₀ _ hq.ne']
  · refine ⟨∅,by simp [(exp_pos _).le],?_⟩
    exact fun w hw hc hf => (hv ⟨w,hw,hc,hf⟩).elim

end Fibre

section Height

variable {I Ω Y : Type*} [Fintype I] [DecidableEq I] {y : Ω → Y}
    {X : Ω → Basis I} {U : Set Ω} {a : ℝ} {n : ℕ} {h b : Ω → ℝ}

def fixed (I : Type*) [Fintype I] (a : ℝ) (n : ℕ) :=
  2 + compare I + log a + log ((n:ℝ)+1)

def fee (I : Type*) [Fintype I] (a : ℝ) (n : ℕ) (h b : Ω → ℝ) (w : Ω) :=
  fixed I a n + h w / ((n:ℝ)+1) + b w

/-- The integer coordinates have a linear, rather than an exponential,
height bound. The relative condition of the reference is logarithmic. -/
def Aligned (y : Ω → Y) (X : Ω → Basis I) (U : Set Ω) (h b : Ω → ℝ) : Prop :=
  ∃ (t : Ω → I → ℤ) (z : Y → (I → ℤ) → Basis I),
    ∀ w ∈ U, (∀ i, |(t w i : ℝ)| ≤ 1+h w) ∧ Fits (exp (b w)) (z (y w) (t w)) (X w)

omit [DecidableEq I] in
theorem fees (I : Type*) [Fintype I] (ha : 1 ≤ a) (n : ℕ)
    {w : Ω} (hh : 0 ≤ h w) (hb : 0 ≤ b w) :
    2 ≤ exp (fee I a n h b w) ∧ a ≤ exp (fee I a n h b w) ∧
    compare I ≤ exp (fee I a n h b w) ∧ 1+h w ≤ exp (fee I a n h b w) ∧
    exp (b w) ≤ exp (fee I a n h b w) := by
  have hd : 0 ≤ compare I := by unfold compare; positivity
  have hv : 0 < (n:ℝ) + 1 := by positivity
  have hu : 0 ≤ h w / ((n:ℝ)+1) := div_nonneg hh hv.le
  have hl := log_nonneg ha
  have hn := log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  unfold fee fixed
  have hcost := add_one_le_exp (2 + compare I + log a + log ((n:ℝ)+1) +
    h w / ((n:ℝ)+1) + b w)
  refine ⟨by linarith,?_,by linarith,?_,exp_le_exp.mpr (by linarith)⟩
  · exact (exp_log (by linarith : 0 < a)).symm.le.trans (exp_le_exp.mpr (by linarith))
  · refine le_trans ?_ (exp_le_exp.mpr (show log ((n:ℝ)+1) + h w / ((n:ℝ)+1) ≤ _
        from by linarith))
    rw [exp_add,exp_log hv]
    have hk := mul_le_mul_of_nonneg_left (add_one_le_exp (h w / ((n:ℝ)+1))) hv.le
    rw [mul_add,mul_div_cancel₀ _ hv.ne'] at hk
    linarith

theorem Aligned.invoice (hz : Aligned y X U h b) (ha : 1 ≤ a) (n : ℕ)
    (hh : ∀ w ∈ U, 0 ≤ h w) (hb : ∀ w ∈ U, 0 ≤ b w) :
    Invoice y X U a (fee I a n h b) := by
  obtain ⟨t,z,ht⟩ := hz
  have hc := fun w hw => fees I ha n (hh w hw) (hb w hw)
  refine ⟨fun w hw => (hc w hw).1,fun w hw => (hc w hw).2.1,
    fun w hw => (hc w hw).2.2.1,t,z,?_⟩
  intro w hw
  exact ⟨fun i => ((ht w hw).1 i).trans (hc w hw).2.2.2.1,
    (ht w hw).2.weaken (hc w hw).2.2.2.2⟩

end Height

section Average

open MeasureTheory
open scoped ENNReal
variable {I W Ω Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {S : Set W} {X : W → Basis I} {a C : ℝ} {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → W} {y : Ω → Y}

/-- The integrable majorants need be defined measurably only on the
source. The label, reference and observation need not be measurable
for this list estimate. -/
structure Moments (μ : Measure Ω) (y : Ω → Y) (X : Ω → Basis I)
    (n : ℕ) (C : ℝ) : Prop where
  data : ∃ (h b : Ω → ℝ) (U : Set Ω),
    MeasurableSet U ∧ (∀ᵐ w ∂μ, w ∈ U) ∧
    Measurable h ∧ Measurable b ∧ Integrable h μ ∧ Integrable b μ ∧
    (∀ w ∈ U, 0 ≤ h w) ∧ (∀ w ∈ U, 0 ≤ b w) ∧
    (∫ w, h w ∂μ) ≤ C*((n:ℝ)+1) ∧ (∫ w, b w ∂μ) ≤ C ∧ Aligned y X U h b

theorem Survey.small (r : Survey X S a) (ha : 1 ≤ a)
    (hp : ∀ᵐ w ∂μ, p w ∈ S) (hm : Moments μ y (X ∘ p) n C)
    {q : ℝ} (hq : price I * (fixed I a n + C + C) ≤ q) :
    ListCost.Small μ y (r.report ∘ p) q := by
  obtain ⟨h,b,U,hU,hU',hh,hb,ih,ib,h0,b0,eh,eb,hz⟩ := hm.data
  obtain ⟨V,hV,hmV,hnV⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hs : ∀ᵐ w ∂μ, w ∈ U ∩ Vᶜ := by
    have hv : ∀ᵐ w ∂μ, w ∉ V := by
      rw [ae_iff]
      simpa using hnV
    exact hU'.and hv
  have ht := hz.invoice ha n h0 b0
  have hf : Invoice y (X ∘ p) (U ∩ Vᶜ) a (fee I a n h b) := by
    obtain ⟨t,z,hz⟩ := ht.fit
    exact ⟨fun w hw => ht.floor w hw.1,fun w hw => ht.base w hw.1,
      fun w hw => ht.dim w hw.1,t,z,fun w hw => hz w hw.1⟩
  have hprice : ∀ w ∈ U, 0 ≤ price I * fee I a n h b w := by
    intro w hw
    exact mul_nonneg (price_pos I).le (one_le_exp_iff.mp (one_le_two.trans (ht.floor w hw)))
  refine ⟨fun w => price I * fee I a n h b w, U ∩ Vᶜ,
    r.packed ha p (fun w hw => by by_contra h; exact hw.2 (hV h)) hf,
    fun w hw => hprice w hw.1,?_,hU.inter hmV.compl,hs,?_⟩
  · exact measurable_const.mul
      ((measurable_const.add (hh.div_const _)).add hb)
  · have ii := (integrable_const (μ := μ) (fixed I a n)).add (ih.div_const ((n:ℝ)+1))
    have ii' : Integrable (fun w => fixed I a n + h w / ((n:ℝ)+1)) μ := ii
    have ij : Integrable (fun w => price I * fee I a n h b w) μ :=
      (ii.add ib).const_mul _
    refine (ofReal_integral_eq_lintegral_ofReal ij (hU'.mono hprice)).symm.le.trans
      (ENNReal.ofReal_le_ofReal ?_)
    unfold fee
    rw [integral_const_mul,integral_add ii' ib,integral_add (integrable_const _)
      (ih.div_const _),integral_const,probReal_univ,one_smul,integral_div]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr eh)) eb) (price_pos I).le).trans hq

end Average

section Rate

/-- The precision can depend on the full distribution, but the
product of constants used to price each label is independent of it. -/
theorem small_cost (I : Type*) [Fintype I] {l : ℕ → ℕ} (hl : Scale.Slow l)
    {C : ℝ} (hc : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, log (a k) ≤ C*(k+1:ℝ))
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      price I * (fixed I (a (l n)) n + B + B) ≤ n * ε := by
  let δ := ε / price I / 3
  have hp := price_pos I
  have hd : 0 < δ := by unfold δ; positivity
  let K := 2 + compare I + C + δ + B + B
  have hs : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs.eventually (Real.isLittleO_log_id_atTop.def hd),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (K/δ)),
    hl.2 (δ/C) (by positivity)] with n hn hk h₁
  have h₂ : log ((n:ℝ)+1) ≤ δ * ((n:ℝ)+1) := by
    simp only [id_eq,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at hn
    exact (le_abs_self _).trans hn
  have h₃ : K ≤ (n:ℝ)*δ := (div_le_iff₀ hd).mp hk
  have h₄ : (l n:ℝ)*C ≤ (n:ℝ)*δ := by
    rw [mul_div_assoc',le_div_iff₀ hc] at h₁
    exact h₁
  calc
    _ ≤ price I * ((n:ℝ)*δ*3) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      unfold K at h₃
      unfold fixed
      linarith [ha (l n)]
    _ = n * ε := by unfold δ; field_simp

end Rate

end LocalTest.Masked.Atlas
end
