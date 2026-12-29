import PositiveFlat
import CartanBorel
import SpectralForms

/-! A one-letter score cannot reproduce a noncentral combination of the
stationary log-singular-value differences. No density condition on the
joint matrix-score law is imposed. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Returns
namespace Critical.Selected.Spectral
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W}
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}
    {I G : Type} [Group G] {sgn : I → G} {g : M × A → I}
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {l : Fin d → ℝ} {absDet : M × A → ℝ} {h : ℝ}
variable {a : ℕ → Paths M A → Fin d → ℝ}

def unpack (x : ℕ → M × A) : Paths M A := ((fun i => (x i).1),fun i => (x i).2)

theorem Model.rigid (Z : Model p a l absDet h ν π shift past)
    (R : Walk p (fun n x => a n (unpack x)) g sgn) (clt : ReductiveInput d)
    (sq : MemLp (surprise p) 2 p) (ma : ∀ n, Measurable (a n))
    (z : Fin d → ℝ) (eq : Z.L z = Z.info) :
    ∃ t : ℝ, z = t • (1 : Fin d → ℝ) := by
  let F (x : ℕ → M × A) (n : ℕ) := diagonalMean (a n (unpack x)) z
  have mf (n : ℕ) : Measurable (fun x => F x n) := by
    have mu : Measurable (unpack (M := M) (A := A)) :=
      (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ).measurable
    change Measurable (fun x => ∑ i, z i * a n (unpack x) i)
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_const.mul ((measurable_pi_apply i).comp ((ma n).comp mu))
  let c := diagonalMean l z - h
  apply R.flat z (bill p c) clt (withCentre_meas z) (bill_measurable c)
    ((memLp_const c).add sq)
  apply symmetric_track Z.law F mf shift Z.info (diagonalMean l z) h Z.signal
  rw [← eq]
  exact Z.forms z

theorem Model.negative_rigid (Z : Model p a l absDet h ν π shift past)
    (R : Walk p (fun n x => a n (unpack x)) g sgn) (clt : ReductiveInput d)
    (sq : MemLp (surprise p) 2 p) (ma : ∀ n, Measurable (a n))
    (z : Fin d → ℝ) (eq : (-Z.L) z = Z.info) :
    ∃ t : ℝ, z = t • (1 : Fin d → ℝ) := by
  obtain ⟨t,ht⟩ := Z.rigid R clt sq ma (-z) (by rw [map_neg];exact eq)
  exact ⟨-t,by rw [neg_smul,← ht,neg_neg]⟩

end Critical.Selected.Spectral
