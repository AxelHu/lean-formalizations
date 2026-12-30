import CurveChart

/-! An estimate for a translated list. Coordinates may be independently
rescaled in advance to put several fine meshes at unit size. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


variable {Ω I J V : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set (Ω × ℝ)}
    {a b : V} {K N : ℕ} {R w M : ℝ} {L : Set V}

omit [Fintype J] [IsFiniteMeasure μ] in
theorem geometric_charge
    (loc : Ω → V) (code : Ω → I) (ref : J → V) (mass : J → ℝ)
    (hl : MeasurableSet L)
    (pos : ∀ j, 0 ≤ mass j) (hp : 0 ≤ M)
    (packing : ∀ z : V, ∃ f : Finset I, f.card ≤ N ∧
      ∀ x, dist (loc x) z ≤ R → code x ∈ f)
    (listed : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∀ z, dist (loc x + travel a b s) z ≤ R → z ∈ L)
    (bill : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∃ j, dist (loc x + travel a b s) (ref j) ≤ R ∧
        μ.real {y | code y = code x} ≤ M * mass j) :
    Charge μ E code mass (fun j => sheet a b (ref j) hl) M N := by
  refine ⟨pos,hp,?_⟩
  intro s hs
  choose f sz nearby using packing
  refine ⟨fun j => f (ref j - travel a b s),fun _ => sz _,?_⟩
  intro x hx
  obtain ⟨j,near,rich⟩ := bill x s hs hx
  refine ⟨j,nearby _ x ?_,rich,?_⟩
  · rw [dist_eq_norm,show loc x - (ref j - travel a b s) =
        loc x + travel a b s - ref j by abel]
    exact (dist_eq_norm _ _).symm.trans_le near
  · intro t ht hxt
    apply sheet_hit
    apply listed x t ht hxt
    rw [dist_eq_norm,show loc x + travel a b t - (ref j + (travel a b t - travel a b s))
        = loc x + travel a b s - ref j by abel]
    exact (dist_eq_norm _ _).symm.trans_le near

/-- Hit-time estimate for a measurable event. Each hit must meet the
list even after an R-perturbation, and there must be one reference cell
within R with enough mass. These two witnesses need not coincide. -/
theorem curve_hits
    (loc : Ω → V) (code : Ω → I) (ref : J → V) (mass : J → ℝ)
    (h : MeasurableSet E) (hl : MeasurableSet L)
    (pos : ∀ j, 0 ≤ mass j) (hp : 0 ≤ M) (hw : 0 ≤ w)
    (sparse : Sparse L a K w ∨ Sparse L b K w)
    (packing : ∀ z : V, ∃ f : Finset I, f.card ≤ N ∧
      ∀ x, dist (loc x) z ≤ R → code x ∈ f)
    (listed : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∀ z, dist (loc x + travel a b s) z ≤ R → z ∈ L)
    (bill : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∃ j, dist (loc x + travel a b s) (ref j) ≤ R ∧
        μ.real {y | code y = code x} ≤ M * mass j) :
    (length μ E)^3 ≤ 192 * N * M * K * w * μ.real univ ^ 2 * ∑ j, mass j := by
  have H := geometric_charge loc code ref mass hl pos hp packing listed bill
  have bound := H.thin h (by positivity : 0 ≤ (K:ℝ)*(2*w))
    (fun j => sheet_thin a b (ref j) hl hw sparse)
  exact bound.trans_eq (by ring)

end FlagRecovery.Curve
