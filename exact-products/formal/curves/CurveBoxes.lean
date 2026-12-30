import SharpHits

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


/-! An actual collection of charts. Different charts may have
different widths, velocities, radii, and numbers of reference cells.
Only the packing and mass constants are taken to be uniform. -/

variable {Ω I J V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

structure Box (Ω I J V : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] where
  src : Measure Ω
  finite : IsFiniteMeasure src
  E : Set (Ω × ℝ)
  meas : MeasurableSet E
  loc : Ω → V
  code : Ω → I
  ref : J → V
  mass : J → ℝ
  pos : ∀ j, 0 ≤ mass j
  a : V
  b : V
  L : Set V
  listedSet : MeasurableSet L
  R : ℝ
  w : ℝ
  width : 0 ≤ w
  K : ℕ
  sparse : Sparse L a K w ∨ Sparse L b K w
  listed : ∀ x s, s ∈ time → (x,s) ∈ E →
    ∀ z, dist (loc x + travel a b s) z ≤ R → z ∈ L

namespace Box

variable (C : Box Ω I J V)

def paid (M : ℝ) (N : ℕ) : Prop :=
  (∀ z : V, ∃ f : Finset I, f.card ≤ N ∧
    ∀ x, dist (C.loc x) z ≤ C.R → C.code x ∈ f) ∧
  (∀ x s, s ∈ time → (x,s) ∈ C.E →
    ∃ j, dist (C.loc x + travel C.a C.b s) (C.ref j) ≤ C.R ∧
      C.src.real {y | C.code y = C.code x} ≤ M * C.mass j)

def input := C.src.real univ
def output [Fintype J] := ∑ j, C.mass j
def hits := radial C.src C.E
def cost := (C.K:ℝ)*(2*C.w)

theorem localized [Fintype J] {M r : ℝ} {N : ℕ}
    (p : 0 ≤ M) (h : C.paid M N) (hr : 0 < r) (u : C.cost ≤ r)
    (k : ℕ) (t : 2 ≤ 2^k*r) :
    C.hits^2 ≤ 16 * (4*r+8*k*r)*N*M*C.input*C.output := by
  letI := C.finite
  have b := sharp_hits C.loc C.code C.ref C.mass C.meas C.listedSet
    C.pos p C.width hr k t C.sparse h.1 C.listed h.2
  have i : 0 ≤ C.src.real univ := measureReal_nonneg
  have o : 0 ≤ ∑ j, C.mass j := Finset.sum_nonneg fun j _ => C.pos j
  unfold hits input output
  apply b.trans
  unfold cost at u
  gcongr

end Box

variable {ι : Type*} {F : ι → Type*} [∀ i, Fintype (F i)]

theorem boxes (C : ∀ i, Box Ω I (F i) V) {M r : ℝ} {N : ℕ}
    (p : 0 ≤ M) (h : ∀ i, (C i).paid M N) (hr : 0 < r)
    (u : ∀ i, (C i).cost ≤ r) (k : ℕ) (t : 2 ≤ 2^k*r)
    (b : Summable fun i => (C i).input) (c : Summable fun i => (C i).output) :
    (Summable fun i => (C i).hits) ∧
    (∑' i, (C i).hits)^2 ≤ 16 * (4*r+8*k*r)*N*M*
      (∑' i, (C i).input) * ∑' i, (C i).output :=
  sum_squares (by positivity)
    (fun _ => integral_nonneg (fun _ => measureReal_nonneg))
    (fun _ => measureReal_nonneg)
    (fun i => Finset.sum_nonneg fun j _ => (C i).pos j)
    b c (fun i => (C i).localized p (h i) hr (u i) k t)

end FlagRecovery.Curve
