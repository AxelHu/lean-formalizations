import Thickness.Letters
import Thickness.Affine

/-! # Collapse, determinant capacity and exact recovery for affine points -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section Collapse

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)} {g : G → Basis (Fin (d+1))}

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Space d} {L : A → G}
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G (Space d)]

/-- This statement is moment-free and does not assume a Lyapunov
theorem. Smallness of the linear part is forced by coding alone. -/
theorem Acts.shrink (ha : Acts D) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : Spans ((iid p).map v) point) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (blockLaw p n).real
      {a | t ≤ ‖D (position L a)‖} ≤ ε := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  obtain ⟨c,hc,h⟩ := ha.spread hs
  let δ := t / ((d:ℝ)+1) * c
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : d * (δ / c) < t := by
    unfold δ
    rw [mul_div_cancel_right₀ _ hc.ne',← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  filter_upwards [test_mass p hv he hδ (mul_pos hc hε)] with n hn
  have hm : Measurable (position L (n := n)) := measurable_position hL _
  have hB : MeasurableSet {a : Fin n → A | t ≤ ‖D (position L a)‖} :=
    measurableSet_le measurable_const (ha.norm_meas.comp hm)
  let P := fun w => position L (takeWord n w)
  have hp : Measurable P := hm.comp (measurable_takeWord _)
  have ht' := measurable_takeWord (A := A) n hB
  have hE : MeasurableSet {z : (ℕ → A) × (ℕ → A) |
      δ ≤ dist (P z.1 • v z.2) (v z.1)} :=
    measurableSet_le measurable_const
      (((hp.comp measurable_fst).smul (hv.comp measurable_snd)).dist (hv.comp measurable_fst))
  apply le_of_mul_le_mul_left _ hc
  rw [blockLaw,Measure.real,Measure.map_apply (measurable_takeWord n) hB]
  apply le_trans _ hn
  apply sections ht' hE hc.le
  apply ae_of_all
  intro w hw
  let S := {x : Space d | δ ≤ dist (P w • x) (v w)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_const.smul measurable_id).dist measurable_const)
  have hb : c ≤ ((iid p).map v).real S := by
    by_contra! h'
    exact (not_lt_of_ge (show t ≤ ‖D (P w)‖ from hw))
      ((h _ _ δ hδ h').trans_lt hsmall)
  rw [Measure.real,Measure.map_apply hv hS] at hb
  exact hb

end Collapse

section Stretch

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)} {g : G → Basis (Fin (d+1))}

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Space d} {L : A → G}
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G (Space d)]

omit [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSMul₂ G (Space d)] [MeasurableMul₂ G] [MeasurableSpace G] in
theorem Acts.loss_total (ha : Acts D) (L : A → G) (n : ℕ) :
    (loss D ∘ position (n := n) L) = additive (loss D ∘ L) := by
  funext a
  exact additive_product L (by simp [loss,ha.one]) ha.loss_add a

variable [NeZero d]

omit [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSMul₂ G (Space d)] [MeasurableMul₂ G] [MeasurableSpace G] in
theorem Acts.stretch_total (ha : Acts D) (L : A → G) (n : ℕ) (a : Fin n → A) :
    stretch D (position L a) ≤ additive (stretch D ∘ L) a :=
  subadd_product L (by simp [stretch,ha.one]) ha.stretch_subadd a

omit [StandardBorelSpace A] in
theorem Acts.stretch_int (ha : Acts D) (hL : Measurable L)
    (hi : Integrable (stretch D ∘ L) p) (n : ℕ) :
    Integrable (stretch D ∘ position L) (blockLaw p n) := by
  apply (additive_int hi n).mono'
    (ha.stretch_meas.comp (measurable_position hL n)).aestronglyMeasurable
  apply ae_of_all
  intro a
  rw [Function.comp_apply,Real.norm_of_nonneg (stretch_nonneg _ _)]
  exact ha.stretch_total _ _ _

theorem Acts.stretch_small (ha : Acts D) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : Spans ((iid p).map v) point)
    (hi : Integrable (stretch D ∘ L) p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ a, (stretch D ∘ position L) a ∂blockLaw p n) ≤ n*ε := by
  obtain ⟨δ,hδ,h⟩ := on_small_events (ha.stretch_meas.comp hL)
    (fun a => stretch_nonneg D (L a)) hi hε
  filter_upwards [ha.shrink hL hv he hs zero_lt_one hδ] with n hn
  let E := {a : Fin n → A | 1 ≤ ‖D (position L a)‖}
  have hm : MeasurableSet E :=
    measurableSet_le measurable_const (ha.norm_meas.comp (measurable_position hL n))
  apply le_trans _ (h n E hm hn)
  apply integral_mono (ha.stretch_int hL hi n) ((additive_int hi n).indicator hm)
  intro a
  by_cases h' : a ∈ E
  · rw [indicator_of_mem h']
    exact ha.stretch_total L n a
  rw [indicator_of_notMem h',Function.comp_apply,stretch,max_eq_left (le_of_not_ge h'),log_one]

end Stretch

section AffineCap

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)} {g : G → Basis (Fin (d+1))}

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Space d} {L : A → G}
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G (Space d)]
variable [Nonempty A] [MeasurableInv G]
    {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    {m : A → M}

variable [NeZero d]

/-- A point-information bound in nats. The boundary distribution
need only span the ambient affine space. We need neither a translation
moment nor a top-exponent assumption. -/
theorem Acts.affine_cap (ha : Acts D) (hL : Measurable L) (hm : Measurable m)
    (hv : Measurable v) (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : Spans ((iid p).map v) point) (hi : Integrable (stretch D ∘ L) p)
    (hj : Integrable (loss D ∘ L) p) :
    0 ≤ (∫ a, (loss D ∘ L) a ∂p) ∧
      excess (iid p) (marks m) first v ≤ ENNReal.ofReal (∫ a, (loss D ∘ L) a ∂p) := by
  apply word_charges hL hm hv he
  intro ε hε
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hε' : 0 < ε/2/d := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (log 3 / (ε/2/d)))
  obtain ⟨n,h₁,h₂,h₃⟩ := ((eventually_gt_atTop 0).and
    (ht.and (ha.stretch_small hL hv he hs hi hε'))).exists
  let S := stretch D ∘ position (n := n) L
  let F := loss D ∘ position (n := n) L
  let c := fun a => (d:ℝ) * (log 3 + S a) + F a
  have hF : Integrable F (blockLaw p n) := by
    rw [show F = _ from ha.loss_total L n]
    exact additive_int hj n
  have hS : Integrable S (blockLaw p n) := ha.stretch_int hL hi n
  have hT : Integrable (fun a => log 3 + S a) (blockLaw p n) :=
    (integrable_const _).add hS
  refine ⟨n,c,h₁,(hT.const_mul _).add hF,?_,?_⟩
  · exact fun r hr => ae_of_all _ fun a => ha.wide (position L a) _ hr
  unfold c
  rw [integral_add (hT.const_mul _) hF,integral_const_mul,integral_add (integrable_const _) hS,
    integral_const,probReal_univ,one_smul,show F = _ from ha.loss_total L n,additive_mean hj n]
  have hh : log 3 + (∫ a, S a ∂blockLaw p n) ≤ n * (ε/2/d) + n * (ε/2/d) :=
    add_le_add ((div_le_iff₀ hε').mp h₂) h₃
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hh hd.le) _).trans
  apply le_of_eq
  field_simp
  ring

end AffineCap

section Application

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open LocalTest.Masked.Sensitivity
open Matrix
open LocalTest.Masked.Infinity
variable {d : ℕ}
variable {A M : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Space d}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G (Space d)] [MeasurableSMul₂ G (Space d)] {L : A → G}
    [StandardBorelSpace G] [MeasurableMul₂ G]
    {g : G → Basis (Fin (d+1))} {T : Set A}
    {F : (ℕ → A) → Basis (Fin d)}

def linearPart (g : G → Basis (Fin (d+1))) (P : G) := linear (g P).val

def volumeLoss (p : Measure A) (L : A → G) (g : G → Basis (Fin (d+1))) :=
  ∫ a, (loss (linearPart g) ∘ L) a ∂p

/-- The determinant capacity is now a conclusion. The geometric tests
and the flag readout are used only at a strict information deficit. -/
theorem dense_cap [NeZero d]
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hd : DenseSL (essential p (fun a => linearPart g (L a))))
    (hn : ∀ x : Space d, ¬ ∀ᵐ a ∂p, L a • x = x)
    (hi : Integrable (stretch (linearPart g) ∘ L) p)
    (hj : Integrable (loss (linearPart g) ∘ L) p)
    (hr : excess (iid p) (marks m) first v < ENNReal.ofReal (volumeLoss p L g) →
      ∃ w : Window, Physical g p L T hv w)
    (hz : excess (iid p) (marks m) first v < ENNReal.ofReal (volumeLoss p L g) →
      ∃ (F : (ℕ → A) → Basis (Fin d)) (R : Space d → Basis (Fin d)),
      BorelFrame F ∧ (∀ᵐ w ∂iid p, F w = R (v w)) ∧
      ∀ᵐ w ∂iid p,
        Upper (((F w)⁻¹ : Basis _).val * linearPart g (L (w 0)) * (F (tailSeq 1 w)).val)) :
    0 ≤ volumeLoss p L g ∧
    excess (iid p) (marks m) first v = min (rate p L m) (ENNReal.ofReal (volumeLoss p L g)) ∧
    (rate p L m ≤ ENNReal.ofReal (volumeLoss p L g) →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  have hact : Acts (linearPart g) := of_homogeneous ha
  have hmat : AEMeasurable (fun a => flat (linearPart g (L a))) p :=
    (hact.coords.comp hL).aemeasurable
  have hc := lifted_core (P := g ∘ L) (fun a => ha (L a))
    (basic_coordinates.irred hmat hd) hn
  have hspan : Spans ((iid p).map v) point := by
    apply (hc.points point_zero).spans hv
    filter_upwards [he] with w hw
    refine ⟨1,?_⟩
    rw [Function.comp_apply,ha,← hw,one_smul]
  let s := excess (iid p) (marks m) first v
  have hbound : 0 ≤ volumeLoss p L g ∧ s ≤ ENNReal.ofReal (volumeLoss p L g) :=
    hact.affine_cap hL hm hv he hspan hi hj
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound.2
  have hreal : s.toReal ≤ volumeLoss p L g := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound.2
    rwa [ENNReal.toReal_ofReal hbound.1] at h
  have small (h : s.toReal < volumeLoss p L g) : s < ENNReal.ofReal (volumeLoss p L g) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr h
  have heq := ENNReal.ofReal_toReal hfin
  refine ⟨hbound.1,?_⟩
  have h := affine_dense hL hm hv he ENNReal.toReal_nonneg hreal heq.symm
    hg ht ha (fun e => hr (small e)) hmat (fun _ => hd) (fun _ => hn) (fun e => hz (small e))
  rw [heq] at h
  exact h

end Application

end LocalTest.Masked.Thickness
end
