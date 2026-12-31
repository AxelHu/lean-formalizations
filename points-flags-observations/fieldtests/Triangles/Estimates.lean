import Triangles.Heads

/-! # Paying for the head by its determinant -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section RatesOfWords

def scale (a : ℝ) (n : ℕ) := exp (a*n)

variable {a b L C u w : ℝ} {n : ℕ}

lemma pos (a : ℝ) (n : ℕ) : 0 < scale a n := exp_pos _

lemma monotone_scale (h : a ≤ b) (n : ℕ) : scale a n ≤ scale b n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma times (a b : ℝ) (n : ℕ) : scale a n * scale b n = scale (a+b) n := by
  rw [scale,scale,scale,add_mul,exp_add]

lemma quotient (a b : ℝ) (n : ℕ) : scale a n / scale b n = scale (a-b) n := by
  rw [scale,scale,scale,sub_mul,exp_sub]

theorem absorb (L : ℝ) (hC : 0 < C) (h : a < b) :
    ∀ᶠ n in atTop, L * scale a n ≤ C * scale b n := by
  have ht := (tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr h))).const_mul L
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_le_nhds hC)] with n hn
  rw [← div_le_iff₀ (pos _ _),mul_div_assoc,quotient]
  exact hn

theorem small (L : ℝ) (hC : 0 < C) (h : a < 0) :
    ∀ᶠ n in atTop, L * scale a n ≤ C := by
  simpa [scale] using absorb L hC h

structure Spectral {d : ℕ} (c s : Block d) (α : ℝ) (n : ℕ) : Prop where
  lo : ∀ i, scale (-c i-α) n ≤ |s i|
  hi : ∀ i, |s i| ≤ scale (-c i+α) n

def Gaps {d : ℕ} (c : Block d) (g : ℝ) : Prop :=
  ∀ i j : Fin d, j < i → c j + g ≤ c i

namespace Spectral

variable {k d : ℕ} {c s : Block d} {α g : ℝ} (h : Spectral c s α n)
include h

theorem ratio (i j : Fin d) :
    scale (c j-c i-2*α) n ≤ |s i / s j| ∧
      |s i / s j| ≤ scale (c j-c i+2*α) n := by
  rw [abs_div]
  have hp := (pos _ _).trans_le (h.lo j)
  constructor
  · rw [show c j-c i-2*α = (-c i-α) - (-c j+α) by ring, ← quotient]
    exact div_le_div₀ (abs_nonneg _) (h.lo i) hp (h.hi j)
  · rw [show c j-c i+2*α = (-c i+α) - (-c j-α) by ring, ← quotient]
    exact div_le_div₀ (pos _ _).le (h.hi i) (pos _ _) (h.lo j)

theorem fast (hg : Gaps c g) (i j : Fin d) (hij : j < i) :
    |s i / s j| ≤ scale (-g+2*α) n :=
  (h.ratio i j).2.trans (monotone_scale (by linarith [hg i j hij]) _)

theorem tail (hc : ∀ i : Fin d, k ≤ i.val → a ≤ c i)
    (i : Fin d) (hi : k ≤ i.val) : |s i| ≤ scale (-a+α) n :=
  (h.hi i).trans (monotone_scale (by linarith [hc i hi]) _)

theorem whole (hc : ∀ i, a ≤ c i) (i : Fin d) : |s i| ≤ scale (-a+α) n :=
  (h.hi i).trans (monotone_scale (by linarith [hc i]) _)

end Spectral

end RatesOfWords

section Slacks

variable {α g δ η t r l b : ℝ} {n d k : ℕ}

def axisError (d : ℕ) (α g : ℝ) (n : ℕ) :=
  (d:ℝ) * (scale α n * scale (-g+2*α) n * scale α n)

def normAt (α : ℝ) (n : ℕ) := 2*scale α n

lemma normAt_pos (α : ℝ) (n : ℕ) : 0 < normAt α n := mul_pos zero_lt_two (pos _ _)

lemma grow_le (α : ℝ) (n : ℕ) : scale α n ≤ normAt α n := by
  unfold normAt
  linarith only [pos α n]

lemma diam_bound (d : ℕ) (h : 3*α < g) :
    ∀ᶠ n in atTop, axisError d α g n ≤ scale α n := by
  have hh : α + (-g+2*α) + α < α := by linarith only [h]
  filter_upwards [absorb d zero_lt_one hh] with n hn
  rw [axisError,times,times]
  simpa only [one_mul] using hn

lemma graph_bound (d : ℕ) (h : 5*α < g) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (d:ℝ) * (2 * ((d:ℝ) *
      (normAt α n * scale (-g+2*α) n * normAt α n)) * normAt α n) ≤ δ := by
  have hh : α + (-g+2*α) + α + α < 0 := by linarith only [h]
  filter_upwards [small (16*(d:ℝ)^2) hδ hh] with n hn
  rw [← times,← times,← times] at hn
  unfold normAt
  convert hn using 1
  ring

lemma projected_width (d : ℕ) (t : ℝ) (h : 3*α < η) :
    ∀ᶠ n in atTop, (d:ℝ) * (normAt α n * scale (-t+α) n * normAt α n) ≤
      scale (η-t) n / 4 := by
  have hh : α + (-t+α) + α < η-t := by linarith only [h]
  filter_upwards [absorb (d*4) (by norm_num : (0:ℝ)<1/4) hh] with n hn
  rw [← times,← times] at hn
  unfold normAt
  convert hn using 1 <;> ring

lemma list_width (d : ℕ) (t : ℝ) (h : 3*α < l) :
    ∀ᶠ n in atTop, 2*((d:ℝ) * (normAt α n * scale (-t+α) n * normAt α n)) ≤
      scale (l-t) n := by
  have hh : α + (-t+α) + α < l-t := by linarith only [h]
  filter_upwards [absorb (d*8) zero_lt_one hh] with n hn
  rw [← times,← times,one_mul] at hn
  unfold normAt
  convert hn using 1
  ring

end Slacks

section Schedule

variable {α g δ η t r b : ℝ} {n d k : ℕ}

def schedule (α g b : ℝ) (n : ℕ) : Sizes where
  a := scale (-b-2*α) n
  b := scale (-b+2*α) n
  M := normAt α n
  r := scale (-g+2*α) n
  pos := pos _ _
  cap := (pos _ _).le
  norm := (normAt_pos _ _).le
  gap := (pos _ _).le

theorem tested_angle (d : ℕ) (b : ℝ) (hg : 4*α < g) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (schedule α g b n).angle d ≤ δ := by
  have hh : α + (-g+2*α) + α < 0 := by linarith only [hg]
  filter_upwards [small (4*(d:ℝ)) hδ hh] with n hn
  rw [← times,← times] at hn
  simp only [Sizes.angle,schedule,normAt]
  convert hn using 1
  ring

theorem tested_strip (d : ℕ) (b : ℝ) (hg : r+8*α < g) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 2 * (schedule α g b n).width d ≤
      Mesh.depth r n * (δ * (schedule α g b n).a) := by
  have hh : α + (-g+2*α) + α + (-b+2*α) < -r + (-b-2*α) := by linarith only [hg]
  filter_upwards [absorb (8*(d:ℝ)) hδ hh] with n hn
  rw [← times,← times,← times,← times (-r) (-b-2*α)] at hn
  change 2 * (schedule α g b n).width d ≤ scale (-r) n * _
  simp only [Sizes.width,Sizes.angle,schedule,normAt]
  convert hn using 1 <;> ring

lemma row_bound (k : ℕ) (b : ℝ) (h : 2*α < η) :
    ∀ᶠ n in atTop, (k:ℝ) * (normAt α n * scale (-b+α) n) ≤
      scale (-b+η) n := by
  have hh : α + (-b+α) < -b+η := by linarith only [h]
  filter_upwards [absorb (2*(k:ℝ)) zero_lt_one hh] with n hn
  rw [← times,one_mul] at hn
  unfold normAt
  convert hn using 1
  ring

lemma graph_norm (k d : ℕ) (h : 2*α < η) :
    ∀ᶠ n in atTop, 2 * ((k:ℝ)*((d:ℝ)*(normAt α n * normAt α n))) ≤
      scale η n := by
  have hh : α + α < η := by linarith only [h]
  filter_upwards [absorb (8*(k:ℝ)*d) zero_lt_one hh] with n hn
  rw [← times,one_mul] at hn
  unfold normAt
  convert hn using 1
  ring

end Schedule

section MassBill

variable {d k n : ℕ} {K : Frame d} {c s : Block d} {α g η δ : ℝ}
    {q : Rates k}

/-- Only the three elementary data about the first plane enter here. -/
structure Split (hk : k ≤ d) (q : Rates k) (c : Block d) : Prop where
  base : ∀ i, q.c ≤ c i
  rest : ∀ i : Fin d, k ≤ i.val → q.t ≤ c i
  total : ∑ i : Fin k, c (Fin.castLE hk i) = q.S

theorem bill {hk : k ≤ d} (he : Split hk q c)
    (h : Spectral c s α n) (hK : CutRecovery.Lower K)
    (hα : k*α ≤ η) :
    (q.scales η n).det ≤ |(headBlock hk K s).det| := by
  rw [determinant hk hK,Finset.abs_prod]
  refine le_trans ?_ (Finset.prod_le_prod
    (fun i _ ↦ (pos _ _).le) (fun i _ ↦ h.lo (Fin.castLE hk i)))
  simp only [scale,← Real.exp_sum,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he.total]
  change scale (-q.S-η) n ≤ scale (-q.S-k*α) n
  exact monotone_scale (by linarith only [hα]) _

end MassBill

end Triangles
end
