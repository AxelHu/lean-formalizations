import Increments.Data
import Increments.Bounds
import LocalUpper.Application

/-! # The effect of the two errors on the dimension of a projection -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Increments
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood

section Defects

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {i : Fin d}

omit [Nonempty Y] [StandardBorelSpace Y] in
theorem lower_from_sum
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (hx : BorelFrame X) (hm : StrictMono e)
    (h : k ≤ d) {D : ℝ}
    (hle : D ≤ Nested.total e h (fun j ↦ (value ν p f v j).toReal)) :
    ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ head h f v (x.1,w)) D x.2 := by
  rcases le_or_gt D 0 with hD|hD
  · exact ae_of_all _ fun x _ hs ↦ LocalUpper.nonnegative _ _ _ (hs.trans_le hD)
  apply Nested.sections (head_m h hf hv)
  intro κ hκ
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  have hb (j : Fin k) := Nat.le_trans j.isLt h
  have hh (j : Fin k) : ENNReal.ofReal ((value ν p f v (j.val+1)).toReal) ≤
      Nested.info (ν.prod (iid p)) Prod.fst letter (point f v) (hb j) := by
    rw [value_at ν p f v (hb j),Nested.report hf hv]
    exact ENNReal.ofReal_toReal_le
  have hh' := Nested.projection (Z := point f v) (L := H)
    (c := fun j ↦ (value ν p f v j).toReal) (Nested.reference a hInv hinv)
    a.ergodic hz hx (hstep.mono fun _ h ↦ ⟨h.first,h.link,h.point⟩)
    hint hmean hm hp h hh (hD.trans_le hle) κ
  exact hh'.mono fun _ hh' _ hs ↦ hh' _ (hs.trans_le hle)

omit [Nonempty Y] [StandardBorelSpace Y] in
theorem stability
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (hx : BorelFrame X) (hm : StrictMono e)
    (hs : 0 < s) (ht : s < prefixSum e (le_refl d))
    (h₁ : prefixSum e i.isLt.le ≤ s) (h₂ : s ≤ prefixSum e i.isLt)
    (h : k ≤ d) :
    ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ head h f v (x.1,w))
      (min (k:ℝ) (lyapunov e s) - toll e s (value ν p f v) h i) x.2 := by
  have C := costs hf hv a hInv hinv hstep hint hmean hp
  exact lower_from_sum hf hv a hInv hinv hstep hint hmean hp hx hm h
    (C.quantitative hm hs ht ((Nested.price_at _ i.isLt.le).trans_le h₁)
      (h₂.trans_eq (Nested.price_at _ i.isLt).symm) h)

end Defects

end Increments
end
