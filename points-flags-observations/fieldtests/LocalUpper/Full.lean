import LocalUpper.Ceiling
import Nested.Decoder

/-! # Saturation and the determinant endpoint -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Saturation

variable {d k : ℕ} {e : Block d} {s : ℝ}

lemma full_dimension (hp : ∀ i, 0 < e i) (hs : 0 < s)
    (ht : prefixSum e (le_refl d) ≤ s) : lyapunov e s = d := by
  unfold lyapunov
  split
  next h =>
    let i := (first_hit h.1 h.2).choose
    have hh := (first_hit h.1 h.2).choose_spec
    have hi : Nested.price e (i.val+1) = s :=
      le_antisymm ((Nested.price_increasing hp (show i.val+1 ≤ d from i.isLt)).trans
        ((Nested.price_at e (le_refl _)).trans_le ht))
        (hh.2.trans_eq (Nested.price_at e i.isLt).symm)
    have hj : i.val+1 = d := by
      by_contra hn
      have h' : i.val+1 < d := lt_of_le_of_ne i.isLt hn
      let j : Fin d := ⟨i.val+1,h'⟩
      have hle := (Nested.price_increasing hp (show j.val+1 ≤ d from j.isLt)).trans
        ((Nested.price_at e (le_refl _)).trans_le ht)
      rw [Nested.price_next,show Nested.price e j.val = s from hi] at hle
      exact (not_lt_of_ge hle) (lt_add_of_pos_right _ (hp j))
    rw [Nested.price_next,Nested.price_at _ i.isLt.le] at hi
    change Past.dimension e s i = d
    unfold Past.dimension
    rw [show s - prefixSum e i.isLt.le = e i by linarith only [hi],
      div_self (hp _).ne']
    exact_mod_cast hj
  rfl

lemma full_sum (h : k ≤ d) (hp : ∀ i, 0 < e i) :
    Nested.total e h (Nested.price e) = k := by
  rw [Nested.by_parts e h (by rw [Nested.price_at _ (Nat.zero_le _)]; simp [prefixSum])]
  have hh (i : Fin k) : Nested.late e h i *
      (Nested.price e (i.val+1) - Nested.price e i.val) = 1 := by
    rw [Nested.late_eq]
    change _ * (Nested.price e ((Fin.castLE h i).val+1) -
      Nested.price e (Fin.castLE h i).val) = _
    rw [Nested.price_next,add_sub_cancel_left,inv_mul_cancel₀ (hp _).ne']
  simp_rw [hh]
  simp

end Saturation

section Full

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {r : ℝ} {s t g : ℝ}

set_option maxHeartbeats 1500000 in
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem full (hv : Measurable v) (hf : Measurable f)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (prefixSum e hk) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)))
    (hk : 0 < k) (h : k ≤ d) :
    ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ head h f v (x.1,w)) k x.2 := by
  apply Nested.sections (head_m h hf hv)
  intro κ hκ
  have heq := full_sum h hp
  rw [← heq]
  refine Nested.projection (Z := point f v) (L := H)
    (Nested.reference a hInv hinv) a.ergodic
    (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))) hx
    (hstep.mono fun _ h ↦ ⟨h.first,h.link,h.point⟩) hint hmean he' hp h ?_ ?_ κ
  · intro i
    rw [Nested.report hf hv,Nested.price_at e (Nat.le_trans i.isLt h)]
    exact hI _ (Nat.succ_pos _) _
  rw [heq]
  exact Nat.cast_pos.mpr hk

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem full_exact (hv : Measurable v) (hf : Measurable f)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (prefixSum e hk) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)))
    (hk : 0 < k) (h : k ≤ d) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p, ExactAt (iid p) (fun y ↦ head h f v (a,y)) k w := by
  have hl := full hv hf hx a hInv hinv hstep hint hmean he' hp hI hk h
  filter_upwards [Measure.ae_ae_of_ae_prod hl] with x hx'
  have hm : Measurable (fun y ↦ head h f v (x,y)) :=
    (head_m h hf hv).comp (measurable_const.prodMk measurable_id)
  exact hx'.and (ambient_at hm)

end Full

end LocalUpper
end
