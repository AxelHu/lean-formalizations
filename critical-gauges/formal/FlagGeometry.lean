import FlagLip

/-! The bounded open cells for a partial flag give the full family of
measurable prefix covers. We use a matrix of representatives for the
limiting flag. Only the right singular frame must be chosen measurably. -/
noncomputable section
open TopologicalSpace MeasureTheory Measure Set Module Matrix
namespace Critical.Selected
open Cuts
variable {d m : ℕ} {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [Countable A] [StandardBorelSpace A]
    {E R : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [MetricSpace R] [BorelSpace R] [CompactSpace R]

local instance : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

local instance : MeasurableSpace (Mat d) := borel _
local instance : BorelSpace (Mat d) := ⟨rfl⟩

structure FlagSetup (p : Measure (M × A)) [IsProbabilityMeasure p] (K : Cuts d)
    (R E : Type*) [MeasurableSpace R] [MetricSpace R]
    [MetricSpace E] [MeasurableSpace E] where
  U : R → Mat d
  continuous : Continuous U
  obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E
  lip : LocallyLipschitz (fun z : R × (K.roots → ℝ) => K.readChart obs (U z.1) z.2)
  X : (ℕ → M × A) → Mat d
  mx : Measurable X
  mo : Measurable (fun t => obs (K.flag (X t)))
  transverse : ∀ r, ∀ᵐ t ∂stream p, K.good (U r * X t)
  left : ∀ n : ℕ, (Fin n → M × A) → R
  right : ∀ n : ℕ, (Fin n → M × A) → R
  mr : ∀ n, Measurable (right n)
  a : ∀ n : ℕ, (Fin n → M × A) → Fin d → ℝ
  ma : ∀ n, Measurable (a n)
  anti : ∀ n w, Antitone (a n w)
  equivariant : ∀ᵐ t ∂stream p, ∀ n : ℕ,
    let w := fun i : Fin n => t i
    K.flag (X t) = K.flag (U (left n w) * diagonal (fun i => Real.exp (a n w i)) *
      (U (right n w) * X (fun j => t (n+j))))

namespace FlagSetup
variable {p : Measure (M × A)} [IsProbabilityMeasure p] {K : Cuts d}
  (S : FlagSetup p K R E) (e : Fin m ≃ K.roots)

def sides (n : ℕ) (y : Paths M A) := rootCost K.roots (S.a n (pastOf n pack y)) ∘ e

def output (x : ℕ → M) (y : ℕ → A) := S.obs (K.flag (S.X (pack (x,y))))

omit [Nonempty A] [Countable A] [StandardBorelSpace A] [BorelSpace E] [BorelSpace R] [CompactSpace R] in
theorem data (n : ℕ) : ∃ u : (Fin n → M × A) → Fin m → ℝ,
    Measurable u ∧ S.sides e n = u ∘ pastOf n pack := by
  refine ⟨fun w => rootCost K.roots (S.a n w) ∘ e,?_,rfl⟩
  exact measurable_pi_lambda _ fun i => ((measurable_pi_apply _).comp
    (S.ma n)).sub ((measurable_pi_apply _).comp (S.ma n))

set_option maxHeartbeats 800000 in
def geometry (q : Fin m) : Geometry p R (S.sides e) S.output := by
  choose L hL lip using K.uniform_decoder (e q) S.obs S.U S.lip
  exact {
    output := fun _ => S.mo.comp ((packed p).measurable.comp measurable_prodMk_left)
    frame := fun n t => S.right n (fun i => t i)
    adapted := fun n => (S.mr n).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)
    stable := by
      intro n z y pre
      exact congrArg (S.right n) (funext fun i => pre i i.isLt)
    G := fun k => {z | S.U z.1 * S.X z.2 ∈ K.cell (k+1)}
    measurable := by
      intro k
      have meas : Measurable (fun z : R × (ℕ → M × A) => (S.U z.1,S.X z.2)) :=
        (S.continuous.measurable.comp measurable_fst).prodMk (S.mx.comp measurable_snd)
      have c : Continuous (fun z : Mat d × Mat d => z.1 * z.2) := continuous_mul
      exact (K.cell_open (k+1)).measurableSet.preimage (c.measurable.comp meas)
    nested := by
      intro i j le z hx
      exact ⟨hx.1,fun a => (hx.2 a).trans_le (add_le_add (Nat.cast_le.mpr le) le_rfl)⟩
    opened := by
      intro k t
      have c : Continuous (fun r => S.U r * S.X t) := S.continuous.mul continuous_const
      exact (K.cell_open (k+1)).preimage c
    cell := fun r => (S.transverse r).mono (fun t h => K.cell_full _ h)
    valid := {y | ∀ n, K.flag (S.X (pack y)) =
      K.flag (S.U (S.left n (pastOf n pack y)) *
        diagonal (fun i => Real.exp (S.a n (pastOf n pack y) i)) *
        (S.U (S.right n (pastOf n pack y)) * S.X (restOf n pack y)))}
    full := (packed p).quasiMeasurePreserving.ae S.equivariant
    K := fun k => (k:ℝ)+1
    L := L
    hK := fun k => by positivity
    hL := hL
    image := by
      intro x k n y
      apply K.cover S.obs _ (S.anti n _) (lip k (S.left n (pastOf n pack (x,y)))) e
      rintro _ ⟨a,⟨pre,valid,small⟩,rfl⟩
      have eq : pastOf n pack (x,a) = pastOf n pack (x,y) := by
        funext i
        exact Prod.ext rfl (congrFun pre i)
      refine ⟨S.U (S.right n (pastOf n pack (x,a))) * S.X (restOf n pack (x,a)),small,?_⟩
      rw [← eq]
      exact congrArg S.obs (valid n).symm
  }

end FlagSetup
end Critical.Selected
