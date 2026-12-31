import Mesh.Tests

/-! # The information needed for adjacent planes -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section ThinTest

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.Atlas Likelihood
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
    {k h i j : Fin d} {ψ : ℕ → Y → C} {δ ρ L J B R η : ℝ}
    {P : Stage d (ℕ → A) Y C (Fin n → A) V}

/-- L is a list exponent after reading the extra coordinates.
J is a conditional small interval exponent, in the same time units. -/
structure Confined (P : Stage d (ℕ → A) Y C (Fin n → A) V)
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (k h : Fin d) (δ ρ L J : ℝ) : Prop where
  word : P.word = takeWord n
  align : P.Aligned v F k h
  angle : P.S.angle d ≤ δ
  radius : 0 ≤ ρ
  width : 2 * P.S.width d ≤ ρ * (δ * P.S.a)
  fine : ∀ᵐ z ∂(iid p).map P.extra, P.Short v (L*n) z
  spread : ∀ᵐ z ∂(iid p).map P.extra, ∀ y : ℝ,
    posterior (iid p) P.extra id z {x ∈ P.good | |(P.tail x).val h k - y| ≤ ρ} ≤ mass (-(J*n))

variable {S : Set (ℕ → A)}

omit [Nonempty Y] [StandardBorelSpace Y] in
theorem Confined.trim (H : Confined P p v F k h δ ρ L J)
    {l β : ℝ≥0∞} (hc : Cells (iid p) (P.report ∘ v) P.word S l β) :
    ∃ Q : Stage d (ℕ → A) Y C (Fin n → A) V, Q.good = P.good ∩ S ∧
      Q.word = takeWord n ∧ Sight Q (iid p) v F k h δ ρ (L*n) (J*n) l β := by
  let Q : Stage d (ℕ → A) Y C (Fin n → A) V :=
    {P with good := P.good ∩ S, good_m := P.good_m.inter hc.measurable}
  refine ⟨Q,rfl,H.word,fun x hx ↦ H.align x hx.1,H.angle,H.radius,H.width,?_,
    fun x hx ↦ hc.light x hx.2,?_,?_⟩
  · intro a
    obtain ⟨E,hE,hl⟩ := hc.list a
    exact ⟨E,hE,fun x hx ↦ hl x hx.2⟩
  · filter_upwards [H.fine] with z hz
    obtain ⟨⟨E,hE,hl⟩,he⟩ := hz
    exact ⟨⟨E,hE,fun x hx ↦ hl x hx.1⟩,fun x hx e y hy ↦ he x hx.1 e y hy.1⟩
  filter_upwards [H.spread] with z hz
  intro y
  apply le_trans _ (hz y)
  exact measure_mono fun _ hx ↦ ⟨hx.1.1,hx.2⟩

end ThinTest

section FinePrice

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.Atlas Likelihood
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
    {k h i j : Fin d} {ψ : ℕ → Y → C} {δ ρ L J B R η : ℝ}
    {P : Stage d (ℕ → A) Y C (Fin n → A) V}

def debt (s B R L J η : ℝ) := s+B-R+L-J+4*η

theorem repay (s B R L J η : ℝ) (n : ℕ) :
    mass ((s+η)*n) * (mass ((B+2*η)*n) * mass ((η-R)*n) * mass (L*n-J*n)) =
      mass (debt s B R L J η*n) := by
  simp only [mass_mul,debt]
  congr 1
  ring

variable [StandardBorelSpace C] [StandardBorelSpace V]
    {S : Set (ℕ → A)}

omit [Nonempty Y] in
theorem Confined.compare (H : Confined P p v F k h δ ρ L J)
    (hc : Cells (iid p) (P.report ∘ v) (takeWord n) S
      (mass ((B+η)*n)) (mass ((η-R)*n)))
    (hv : Measurable v) (hf : BorelFrame F) (hz : Visible (iid p) v F h.val)
    (hk : k.val + 1 = h.val) (he : Edge k h i j) (hd : 0 < δ)
    (ha : (iid p).map (pair v n) ≪ prior p v n) (s : ℝ) :
    redraw (iid p) hv id {z | 3 * δ ≤ |direction (F z.1) k h i j -
      direction (F z.2) k h i j|} ≤
      iid p (P.good ∩ S)ᶜ +
        (iid p (P.good ∩ S)ᶜ + mass (-η*n) + iid p (Likelihood.pass p v (s+η) n)ᶜ) +
        mass (debt s B R L J η*n) := by
  obtain ⟨Q,hg,hw,h⟩ := H.trim (l := mass ((B+η)*n)) (β := mass ((η-R)*n))
    (S := S) (by rwa [H.word])
  have hu : Ceiling (iid p) v Q.word (Likelihood.pass p v (s+η) n)
      ((iid p).map Q.word) (mass ((s+η)*n)) := by
    rw [hw]
    exact Likelihood.ceiling hv ha _
  have h' := h.pair hv hf hz hk he hd (pass_m p hv _ _) hu (mass ((B+2*η)*n))
  rw [hg,cancel_list,repay] at h'
  exact h'

end FinePrice

section Neighbors

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.Atlas Likelihood
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C : Type*} [MeasurableSpace C] [StandardBorelSpace C] {ψ : ℕ → Y → C}
    {V : ℕ → Type*} [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)]
    {B R : ℝ}

/-- The gain needed at every adjacent pair may be measured against
a strictly positive unrecovered point rate. -/
def Neighbors (V : ℕ → Type*) [∀ a, MeasurableSpace (V a)]
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (ψ : ℕ → Y → C) (g : ℝ) : Prop :=
  ∀ k h : Fin d, k.val + 1 = h.val → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ → ℕ) (P : ∀ a, Stage d (ℕ → A) Y C (Fin (N a) → A) (V a))
      (ρ : ℕ → ℝ) (L J : ℝ), g < J-L ∧ Tendsto N atTop atTop ∧
      (∀ᶠ a in atTop, (P a).report = ψ (N a) ∧ Confined (P a) p v F k h δ (ρ a) L J) ∧
      Tendsto (fun a ↦ iid p (P a).goodᶜ) atTop (𝓝 0)

theorem Neighbors.angles (H : Neighbors V p v F ψ (s+B-R))
    (hc : Prices (iid p) v takeWord ψ B R)
    (hv : Measurable v) (hf : BorelFrame F) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) : AngleTests (iid p) hv F := by
  intro k h hk hz i j hij δ hd
  obtain ⟨N,P,ρ,L,J,hJ,hN,ht,hg⟩ := H k h hk δ hd
  let η := (J-L-(s+B-R))/8
  have hη : 0 < η := div_pos (sub_pos.mpr hJ) (by norm_num)
  have hd' : debt s B R L J η < 0 := by unfold debt η; linarith
  obtain ⟨S,hS,hc'⟩ := hc η hη
  obtain ⟨ha,hq⟩ := prefix_bound hv hU he hm hi hs (lt_add_of_pos_right s hη)
  have hx : Tendsto (fun n ↦ iid p (Likelihood.pass p v (s+η) n)ᶜ) atTop (𝓝 0) :=
    Likelihood.discard (pass_m p hv (s+η)) hq
  have hgood := Likelihood.retain hg (hS.comp hN)
  have hlim := (hgood.add ((hgood.add ((mass_zero (neg_neg_of_pos hη)).comp hN)).add
    (hx.comp hN))).add ((mass_zero hd').comp hN)
  simp only [zero_add,Function.comp_def] at hlim
  unfold NoGap Measure.real
  refine (congrArg ENNReal.toReal (nonpos_iff_eq_zero.mp ?_)).trans ENNReal.toReal_zero
  apply ge_of_tendsto hlim
  filter_upwards [ht,hN.eventually hc'] with a hP hS'
  rw [← hP.1] at hS'
  exact hP.2.compare hS' hv hf hz hk hij hd (ha _) s

end Neighbors

end Mesh
end
