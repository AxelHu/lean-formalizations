import Descent.Tests

/-! # A variable reading horizon in the single-scale test -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

section Pad

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Y]
    [Group G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {T : Set A}
    {v : (ℕ → A) → Y} {hv : Measurable v} {k m : ℕ}
/-- A test that stops reading after k letters is an event for every
longer experiment on the same sample. -/
def shorten (h : k ≤ m) (z : (Fin m → A) × Y) : (Fin k → A) × Y :=
  (fun i => z.1 (Fin.castLE h i),z.2)

omit [MeasurableSpace G] in
theorem shorten_meas (h : k ≤ m) : Measurable (shorten (Y := Y) (A := A) h) :=
  (measurable_pi_lambda _ fun i => (measurable_pi_apply (Fin.castLE h i)).comp measurable_fst).prodMk
    measurable_snd

theorem pad (h : k ≤ m) {E : Set ((Fin k → A) × Y)} (hE : MeasurableSet E) (g : G) :
    (row p G hv m g).real (shorten h ⁻¹' E) = (row p G hv k g).real E := by
  rw [Measure.real,Measure.real,row,row,law_apply,law_apply,
    Measure.map_apply ((measurable_takeWord _).prodMk (measurable_const.smul hv))
      (shorten_meas h hE),
    Measure.map_apply ((measurable_takeWord _).prodMk (measurable_const.smul hv)) hE]
  rfl

end Pad

section Window

/-- Single-resolution constants. Their values need not be uniform across
different systems or deficit parameters. -/
structure Window where
  b : ℝ
  γ : ℝ
  τ : ℝ
  B : ℝ
  H : ℝ
  C₁ : ℝ
  C₂ : ℝ
  first : ℕ
  success : 0 < b
  hit : b ≤ 1
  decay : 0 < γ
  gap : 0 < τ
  radius : 0 < B
  error : 0 < H
  depth : 0 ≤ C₁
  time : 0 ≤ C₂

namespace Window

/-- Take the reciprocal base radius larger by 2^d. This allows even
a very small positive constant in the physical test. -/
theorem widen (w : Window) (C : ℝ) : ∃ d : ℕ, C ≤ w.B * (2:ℝ)^d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (C / w.B) (by norm_num : (1:ℝ) < 2)
  exact ⟨d,by rw [mul_comm]; exact (div_lt_iff₀ w.radius).mp hd |>.le⟩

theorem absorb_mul {a b γ δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : δ < γ) :
    ∀ᶠ i : ℕ in atTop, a * (2:ℝ)^(-(γ*i)) ≤ b * (2:ℝ)^(-(δ*i)) := by
  filter_upwards [absorb h (div_pos hb ha)] with i hi
  apply (mul_le_mul_of_nonneg_left hi ha.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ ha.ne']

theorem scales (w : Window) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ l : ℕ, log ((2:ℝ)^(d + ⌈w.C₁*l⌉₊)) ≤ C*(l+1:ℝ)) ∧
      (∀ l : ℕ, (⌈w.C₂*l⌉₊:ℝ) ≤ C*(l+1:ℝ)) := by
  let D := ((d:ℝ)+w.C₁+1)*log 2
  have hd := w.depth
  have ht := w.time
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max D (w.C₂+1),lt_of_lt_of_le (by linarith) (le_max_right _ _),?_,?_⟩
  · intro l
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [log_pow,Nat.cast_add]
    unfold D
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hl.le
    have hb := Nat.ceil_lt_add_one (mul_nonneg hd (Nat.cast_nonneg l))
    nlinarith only [hb,hd,Nat.cast_nonneg (α := ℝ) l,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) l)]
  intro l
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hb := Nat.ceil_lt_add_one (mul_nonneg ht (Nat.cast_nonneg l))
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

end Window

end Window

section Physical

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Y]
    [Group G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {T : Set A}
    {v : (ℕ → A) → Y} {hv : Measurable v} {k m : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I} {w : Window}
/-- A single test at the physical radius 2^(-J). In contrast with
the bookkeeping in the multiscale estimate, k is local to this test. -/
def AtScale (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p]
    (hv : Measurable v) (w : Window) (S : Set G) (x : G) (i J k : ℕ) : Prop :=
  ∃ E : Set ((Fin k → A) × Y), MeasurableSet E ∧
    (∀ y ∈ S, rel (g x) (g y) ≤ w.B / (2:ℝ)^(J+i) →
      w.b ≤ (row p G hv k y).real E) ∧
    (∀ y ∈ S, (2:ℝ)^(-(w.τ*i)) / (w.B*2^J) ≤ rel (g x) (g y) →
      rel (g x) (g y) ≤ w.B / (2:ℝ)^J →
      (row p G hv k y).real E ≤ w.H * (2:ℝ)^(-(w.γ*i)))

def Physical (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p]
    (L : A → G) (T : Set A) (hv : Measurable v) (w : Window) : Prop :=
  ∀ i : ℕ, w.first ≤ i → ∀ J : ℕ, w.C₁*i ≤ J → ∀ n : ℕ, 0 < n →
    ∀ x ∈ position L '' words T n, ∃ k : ℕ, k ≤ ⌈w.C₂*i⌉₊ ∧
      AtScale g p hv w (position L '' words T n) x i J k

theorem AtScale.extend {S : Set G} {x : G} {i J : ℕ}
    (h : AtScale g p hv w S x i J k) (hk : k ≤ m) :
    AtScale g p hv w S x i J m := by
  obtain ⟨E,hE,hit,miss⟩ := h
  refine ⟨shorten hk ⁻¹' E,shorten_meas hk hE,?_,?_⟩
  · intro y hy ht
    rw [pad hk hE]
    exact hit y hy ht
  intro y hy hl hr
  rw [pad hk hE]
  exact miss y hy hl hr

theorem Physical.common (h : Physical g p L T hv w) {i J l : ℕ}
    (hi : w.first ≤ i) (hJ : w.C₁*i ≤ J) (hl : i ≤ l)
    (n : ℕ) (x : G) (hx : x ∈ position L '' words T n) :
    AtScale g p hv w (position L '' words T n) x i J ⌈w.C₂*l⌉₊ := by
  by_cases hn : 0 < n
  · obtain ⟨k,hk,ht⟩ := h i hi J hJ n hn x hx
    exact ht.extend (hk.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hl) w.time)))
  have hn' := Nat.eq_zero_of_not_pos hn
  subst n
  obtain ⟨a,_,rfl⟩ := hx
  refine ⟨univ,MeasurableSet.univ,?_,?_⟩
  · intro y _ _
    simpa using w.hit
  rintro _ ⟨b,_,rfl⟩ hr
  have he : a = b := Subsingleton.elim _ _
  have hzero : rel (g (position L a)) (g (position L b)) = 0 := by
    rw [he,rel,inv_mul_cancel]
    exact dist_self _
  rw [hzero] at hr
  have hp := w.radius
  exact False.elim ((not_lt.mpr hr) (by positivity))

end Physical

end LocalTest.Masked.Descent
end
