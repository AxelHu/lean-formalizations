import SpectralSelect

/-! One-step equivariance in the original coordinates propagates
to every initial segment of a single iid realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral
open Module Matrix WithLp
variable {d : ℕ}

open Cuts
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {B : M × A → Op d} {K : Cuts d}
    {X : (ℕ → M × A) → Mat d}


theorem one_frame : coordinates d 1 = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  rw [coordinates_apply]
  change x = toLp 2 ((1 : Mat d) *ᵥ ofLp x)
  rw [Matrix.one_mulVec]

theorem transport {D F : Mat d} (e : K.flag D = K.flag F) (L : Mat d) :
    K.flag (L * D) = K.flag (L * F) := by
  funext k
  simp only [Cuts.flag,Cuts.plane_mul]
  exact congrArg (Submodule.map L.mulVecLin) (congrFun e k)

def Equivariant (p : Measure (M × A)) [IsProbabilityMeasure p] (B : M × A → Op d)
    (K : Cuts d) (X : (ℕ → M × A) → Mat d) :=
  ∀ᵐ t ∂Critical.Selected.stream p,
    K.flag (X t) = K.flag (coordinates d (B (t 0)) * X (fun j => t (1+j)))

theorem Equivariant.all (e : Equivariant p B K X) :
    ∀ᵐ t ∂Critical.Selected.stream p, ∀ n : ℕ,
      K.flag (X t) = K.flag (coordinates d (prefixMap B t n) * X (fun j => t (n+j))) := by
  have step : ∀ᵐ t ∂Critical.Selected.stream p, ∀ n : ℕ,
      K.flag (X (fun j => t (n+j))) =
        K.flag (coordinates d (B (t n)) * X (fun j => t ((n+1)+j))) := by
    refine ae_all_iff.mpr fun n => ?_
    have law := fresh_law (MeasurePreserving.id (Critical.Selected.stream p)) n
    filter_upwards [law.quasiMeasurePreserving.ae e] with t h
    simpa only [restOf,id_eq,add_zero,Nat.add_assoc] using h
  filter_upwards [step] with t h
  intro n
  induction n with
  | zero => simp only [prefix_zero,one_frame,one_mul,zero_add]
  | succ n ih =>
    rw [prefix_succ,coordinates_mul,Matrix.mul_assoc]
    exact ih.trans (transport (h n) _)

end Critical.Selected.Spectral
end
