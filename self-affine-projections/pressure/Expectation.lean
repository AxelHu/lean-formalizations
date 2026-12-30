import ProductSampling
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


variable {Ω C R : Type*} [Fintype Ω] [NormedField R] [NormedAlgebra ℝ R]

def mean (P : Law Ω) (f : Ω → R) : R := ∑ x, P.p x • f x

theorem mean_norm (P : Law Ω) (f : Ω → R) : ‖mean P f‖ ≤ l1 P f := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (P.pos i)]

theorem mean_const (P : Law Ω) (c : R) : mean P (fun _ => c) = c := by
  rw [mean, ← sum_smul, P.total, one_smul]

theorem mean_mul (P : Law Ω) (c : R) (f : Ω → R) :
    mean P (fun x => c * f x) = c * mean P f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => (Algebra.mul_smul_comm _ _ _).symm

theorem mean_mul_right (P : Law Ω) (c : R) (f : Ω → R) :
    mean P (fun x => f x * c) = mean P f * c := by
  unfold mean
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (Algebra.smul_mul_assoc _ _ _).symm

theorem mean_pair (P : Law Ω) (f : Ω × Ω → R) :
    mean P (fun x => mean P (fun y => f (x,y))) =
    ∑ z, (P.p z.1 * P.p z.2) • f z := by
  rw [Fintype.sum_prod_type]
  simp only [mean, smul_sum, mul_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]

theorem exchange_mean (row : ι → Law C) (s : Finset ι)
    (f : (ι → C) × (ι → C) → R) :
    mean (productLaw row) (fun x => mean (productLaw row) (fun y => f (x,y))) =
      mean (productLaw row) (fun x =>
        mean (productLaw row) (fun y => f (exchange s (x,y)))) := by
  rw [mean_pair, mean_pair (productLaw row) (fun z => f (exchange s z))]
  symm
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ (exchange_involutive s))
  intro z
  exact congrArg (· • f (exchange s z)) (exchange_weight row s z)

theorem real_mean (P : Law Ω) (f : Ω → ℝ) : mean P f = avg P f := rfl

end Sample

end FlagRecovery.Pressure
