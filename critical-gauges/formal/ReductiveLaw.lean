import PositiveReturn
import CentralLift
import ShuffleTest
import DiagonalPrices
import AffineFrame

/-! The external reductive CLT is used on SL or on SL times
one positive scalar factor. The scalar is recorded by its logarithm. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Address
open Critical.Shuffle Critical.Selected
namespace Critical.Returns
variable {d : ℕ}

scoped instance : TopologicalSpace (SLg (Fin d)) :=
  TopologicalSpace.induced (fun g => g.val) inferInstance

abbrev Torus (d : ℕ) := SLg (Fin d) × ℝ

def cartan (g : SLg (Fin d)) (i : Fin d) :=
  Real.log ((Matrix.toEuclideanLin g.val).singularValues i)

def evaluate (u : Fin d → ℝ) (w : List (Torus d)) :=
  diagonalMean (cartan (w.map Prod.fst).prod) u + (w.map Prod.snd).sum

def withCentre (u : Fin d → ℝ) (y : ℕ → Torus d) (n : ℕ) :=
  evaluate u (readWord y n)

def spreads (u : Fin d → ℝ) :=
  ∃ v : Fin d → ℝ, (∑ i, v i) = 0 ∧ diagonalMean v u ≠ 0

theorem constant_of_flat {u : Fin d → ℝ} (h : ¬spreads u) :
    ∃ t : ℝ, u = t • (1 : Fin d → ℝ) := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl emp => exact ⟨0,Subsingleton.elim _ _⟩
  | inr ex =>
    obtain ⟨i⟩ := ex
    refine ⟨u i,?_⟩
    funext j
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    by_contra ne
    apply h
    refine ⟨axis j - axis i,?_,?_⟩
    · simp [axis,Pi.single_apply,Finset.sum_sub_distrib]
    · have sym : ∀ x, diagonalMean x u = diagonalMean u x := by
        intro x
        simp [diagonalMean,mul_comm]
      rw [sym,map_sub,axis_price,axis_price]
      exact sub_ne_zero.mpr ne

variable [MeasurableSpace (Torus d)]

def Full (μ : Measure (Torus d)) :=
  ∀ H : Lift (Fin d), (∀ x ∈ μ.support, H.has x.1 x.2) → ∀ g, H.has g 0

def Second (μ : Measure (Torus d)) :=
  ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (y : X → Torus d)
    (b : X → ℝ), MeasurePreserving y ν μ ∧ Integrable (fun x => (b x)^2) ν ∧
      ∀ᵐ x ∂ν, |(y x).2| ≤ b x ∧ ∀ i, |cartan (y x).1 i| ≤ b x

/-- Scalar consequence of the LLN and the reductive Cartan CLT.
The functional is nonzero on the derived directions. The subgroup
condition allows a trivial central projection as well. -/
def ReductiveInput (d : ℕ) [MeasurableSpace (Torus d)] :=
  ∀ (μ : Measure (Torus d)) [IsProbabilityMeasure μ], Full μ → Second μ →
    ∀ u : Fin d → ℝ, spreads u →
    ∃ (l : ℝ) (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      (∀ᵐ x ∂iid μ, Tendsto (fun n : ℕ => withCentre u x n / n) atTop (𝓝 l)) ∧
       ρ ≠ Measure.dirac 0 ∧
       TendstoInDistribution
         (fun n x => (withCentre u x n - n*l) / Real.sqrt n) atTop id (fun _ => iid μ) ρ

theorem flat_of_bounded (μ : Measure (Torus d)) [IsProbabilityMeasure μ]
    (clt : ReductiveInput d) (density : Full μ) (moment : Second μ)
    (u : Fin d → ℝ) (bound : ∀ᵐ x ∂iid μ, ∃ B, ∀ n, |withCentre u x n| ≤ B) :
    ∃ t : ℝ, u = t • (1 : Fin d → ℝ) := by
  apply constant_of_flat
  intro pos
  obtain ⟨l,ρ,hρ,rate,nonzero,law⟩ := clt μ density moment u pos
  obtain ⟨x,hx,B,hB⟩ := (rate.and bound).exists
  have eq : l = 0 := by
    apply tendsto_nhds_unique hx
    have hi : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun _ => norm_nonneg _) ?_
    intro n
    simp only [sub_zero,Real.norm_eq_abs,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hB _) (by positivity)
  apply nonzero_limit law nonzero
  filter_upwards [bound] with y hy
  obtain ⟨C,hC⟩ := hy
  simpa only [eq,mul_zero,sub_zero] using bounded_over_sqrt hC

end Critical.Returns
