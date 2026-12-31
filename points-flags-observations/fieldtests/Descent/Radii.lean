import Descent.Windows

/-! # Annuli with arbitrary fixed width and error prefactor -/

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

section Scale

namespace Window

variable {w : Window} {C r : ℝ} {i j d t : ℕ}

theorem inner (hd : C ≤ w.B * 2^d)
    (h : 2^j * (2^(d+t) * r) ≤ C * (1/(2:ℝ)^i)) :
    r ≤ w.B / (2:ℝ)^(j+t+i) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at h
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^d)
  convert h.trans hd using 1
  rw [pow_add,pow_add,pow_add]
  ring

theorem outer (hd : C ≤ w.B * 2^d)
    (h : 2^j * (2^(d+t) * r) ≤ C) : r ≤ w.B / (2:ℝ)^(j+t) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^d)
  convert h.trans hd using 1
  rw [pow_add,pow_add]
  ring

theorem lower (hC : 0 < C)
    (hi : (C * 2^d) * (2:ℝ)^(-(w.τ*i)) ≤ w.B * (2:ℝ)^(-(w.τ/2*i)))
    (h : (2:ℝ)^(-(w.τ/2*i)) ≤ C * (2^j * (2^(d+t) * r))) :
    (2:ℝ)^(-(w.τ*i)) / (w.B*2^(j+t)) ≤ r := by
  apply (div_le_iff₀ (mul_pos w.radius (by positivity))).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C * 2^d)
  convert hi.trans (mul_le_mul_of_nonneg_left h w.radius.le) using 1
  rw [pow_add,pow_add]
  ring

end Window

end Scale

section Convert

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Y]
    [Group G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {T : Set A}
    {v : (ℕ → A) → Y} {hv : Measurable v} {k m : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I} {w : Window}
/-- A single-resolution test gives the simultaneous tests, with
the original observation at every word length, chart and scale.
Any positive physical width and any fixed miss prefactor suffice. -/
theorem Physical.rings [Nonempty I] (h : Physical g p L T hv w) :
    ∃ u : Parameters, Rings g p L T hv u := by
  have hC : 0 < Atlas.compare I := by unfold Atlas.compare; positivity
  obtain ⟨d,hd⟩ := w.widen (Atlas.compare I)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Window.absorb_mul (by positivity : 0 < Atlas.compare I * 2^d)
      w.radius (half_lt_self w.gap)).and
      (Window.absorb_mul w.error zero_lt_one (half_lt_self w.decay)))
  let u : Parameters := ⟨4^Fintype.card (I × I),w.b,w.γ/2,w.τ/2,max w.first N,
    w.success,half_pos w.decay,half_pos w.gap⟩
  refine ⟨u,w.hit,le_rfl,?_⟩
  obtain ⟨C,hC',hlog,hk⟩ := w.scales d
  refine ⟨fun l => 2^(d + ⌈w.C₁*l⌉₊),fun l => ⌈w.C₂*l⌉₊,C,hC',
    fun l => one_le_pow₀ (by norm_num),hlog,hk,Eventually.of_forall ?_⟩
  intro l n j x hx i hi hl
  have hJ : w.C₁*i ≤ (↑(j + ⌈w.C₁*l⌉₊) : ℝ) := by
    rw [Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) w.depth).trans
      ((Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  obtain ⟨E,hE,hit,miss⟩ := h.common (le_trans (le_max_left _ _) hi) hJ hl n x hx
  obtain ⟨hr,hb⟩ := hN i (le_trans (le_max_right _ _) hi)
  refine ⟨E,hE,?_,?_⟩
  · intro y hy ht
    exact hit y hy (Window.inner hd ht)
  intro y hy h₁ h₂
  rw [one_mul] at hb
  exact (miss y hy (Window.lower hC hr h₁) (Window.outer hd h₂)).trans hb

end Convert

section Pick

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Y]
    [Group G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {T : Set A}
    {v : (ℕ → A) → Y} {hv : Measurable v} {k m : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I} {w : Window}
theorem choose_tests [Nonempty I] {P : Prop}
    (h : P → ∃ w : Window, Physical g p L T hv w) :
    ∃ u : Parameters, P → Rings g p L T hv u := by
  by_cases hp : P
  · obtain ⟨w,hw⟩ := h hp
    obtain ⟨u,hu⟩ := hw.rings
    exact ⟨u,fun _ => hu⟩
  exact ⟨⟨0,1,1,1,0,zero_lt_one,zero_lt_one,zero_lt_one⟩,fun h' => (hp h').elim⟩

end Pick

end LocalTest.Masked.Descent
end
