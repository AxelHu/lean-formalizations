import SampleSurprise

/-!
Information shared by two neighboring angular partitions. The same
four tests can be used for every block, including a grid offset
chosen from the entire sample. No uniform ergodic rate is assumed.
-/

noncomputable section
namespace FlagRecovery.Charge
open MeasureTheory Filter
open scoped ENNReal

/-- A is fixed in the conditioning. U is a finer angular cell and
V is a local record. Every mass in one square uses the same prefix. -/
structure JointCell where
  u : Cells
  v : Cells
  vAfter : Cells
  uAfter : Cells
  root : u.parent = v.parent
  left : u.atom = vAfter.parent
  right : v.atom = uAfter.parent
  common : vAfter.atom = uAfter.atom

theorem JointCell.chain (p : JointCell) :
    p.v.price + p.uAfter.price = p.u.price + p.vAfter.price := by
  unfold Cells.price
  rw [p.root, p.left, p.right, p.common]
  ring

structure Window where
  initial : Cells
  early : JointCell
  late : JointCell

namespace Window

def error (p : Window) := max (p.initial.price - p.late.u.price) 0

/-- A prefix extension is tested from time zero, at the earlier
time, and at the later time. All logarithms are natural. -/
structure Estimates (p : Window) (h : ℝ) : Prop where
  whole : p.late.u.price ≤ p.initial.price + h
  first : p.early.u.price ≤ p.initial.price + h
  reverse : p.late.uAfter.price ≤ p.early.uAfter.price + h
  direct : p.late.v.price ≤ p.early.v.price + h

variable {p : Window} {h : ℝ}

theorem cap (e : Estimates p h) (hp : 0 ≤ h) :
    p.error ≤ p.initial.price - p.late.u.price + h := by
  apply max_le
  · linarith
  · linarith only [e.whole]

theorem transfer (e : Estimates p h) :
    p.late.v.price - h ≤ p.early.v.price ∧
    p.early.v.price ≤ p.late.v.price + p.error + p.early.vAfter.price + 2*h := by
  constructor
  · linarith only [e.direct]
  · have u : p.initial.price - p.late.u.price ≤ p.error := le_max_left _ _
    linarith only [u,p.early.chain,p.late.chain,p.late.vAfter.nonnegative,e.first,e.reverse]

/-- Pay E only for the upper transfer. A single block may use this estimate
in both directions. The bound retains the actual cost of the list. -/
theorem cost (e : Estimates p h) (hp : 0 ≤ h) :
    |p.early.v.price - p.late.v.price| ≤
      p.initial.price - p.late.u.price + p.early.vAfter.price + 3*h := by
  obtain ⟨lo,hi⟩ := transfer e
  exact abs_le.mpr ⟨by linarith only [lo,e.whole,hp,p.early.vAfter.nonnegative],
    by linarith only [hi,cap e hp]⟩

variable {Ω B I J : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure Ω} {T : ℕ → Type*} [∀ n, Fintype (T n)]

def Matches (p : Window) (f : Fin 4 → ℝ≥0∞) : Prop :=
  p.initial.ratio p.late.u = f 0 ∧
  p.initial.ratio p.early.u = f 1 ∧
  p.early.uAfter.ratio p.late.uAfter = f 2 ∧
  p.early.v.ratio p.late.v = f 3

theorem comparisons (r : Fin 4 → ∀ n, T n → Trial μ B I J) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i : T n, ∀ p : Window,
      p.Matches (fun j => (r j n i).value x) →
      p.Estimates (logFee n (Fintype.card (T n))) := by
  filter_upwards [simultaneous (r 0),simultaneous (r 1),
    simultaneous (r 2),simultaneous (r 3)] with x a b c d
  filter_upwards [a,b,c,d] with n u v w z
  intro i p mp
  obtain ⟨s₀,s₁,s₂,s₃⟩ := mp
  exact ⟨u i _ _ s₀,v i _ _ s₁,w i _ _ s₂,z i _ _ s₃⟩

end Window
end FlagRecovery.Charge
