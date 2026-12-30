import BandReduction
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Band
open scoped ComplexConjugate
open Finset
variable {ι X : Type*}

def pair (u v : X → ℂ) (p : X) : ℂ := u p * conj (v p)

theorem parts (s : Finset ι) (u : ι → X → ℂ) (x : X) :
    ‖∑ i ∈ s, u i x‖ ^ 2 =
    ∑ i ∈ s, ∑ j ∈ s, (pair (u i) (u j) x).re := by
  have hs := congrArg Complex.re (Complex.mul_conj (∑ i ∈ s, u i x))
  rw [map_sum, sum_mul, Complex.re_sum, Complex.ofReal_re] at hs
  rw [Complex.sq_norm, ← hs]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, Complex.re_sum]
  rfl

variable [MeasurableSpace X] {ρ : Measure X}

def cost (ρ : Measure X) (u v : X → ℂ) : ℝ :=
  ∫ p, (pair u v p).re ∂ρ

theorem expansion (s : Finset ι) (u : ι → X → ℂ)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (pair (u i) (u j)) ρ) :
    (∫ p, ‖∑ i ∈ s, u i p‖ ^ 2 ∂ρ) =
    ∑ i ∈ s, ∑ j ∈ s, cost ρ (u i) (u j) := by
  have h : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun p => (pair (u i) (u j) p).re) ρ :=
    fun i hi j hj => (hint i hi j hj).re
  simp_rw [parts]
  rw [integral_finset_sum s (fun i hi => integrable_finset_sum s (h i hi))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finset_sum s (h i hi)]
  rfl

omit [MeasurableSpace X] in
theorem cross_bound {u v a b : X → ℂ} {p : X} {m n ε : ℝ}
    (hm : 0 ≤ m) (he : 0 ≤ ε)
    (hv : ‖v p‖ ≤ n) (ha : ‖a p‖ ≤ m)
    (hu : ‖u p - a p‖ ≤ ε * m) (hb : ‖v p - b p‖ ≤ ε * n) :
    (pair u v p).re ≤ (pair a b p).re + 2 * ε * m * n := by
  suffices h : (pair u v p).re - (pair a b p).re ≤ 2 * ε * m * n by linarith
  rw [← Complex.sub_re]
  apply (Complex.re_le_norm _).trans
  have eq : pair u v p - pair a b p =
      (u p - a p) * conj (v p) + a p * conj (v p - b p) := by
    unfold pair
    rw [map_sub]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h₁ := mul_le_mul hu hv (norm_nonneg _) (mul_nonneg he hm)
  have h₂ := mul_le_mul ha hb (norm_nonneg _) hm
  linarith

theorem freeze [IsFiniteMeasure ρ] {u v a b : X → ℂ} {m n ε : ℝ}
    (hm : 0 ≤ m) (he : 0 ≤ ε)
    (hv : ∀ p, ‖v p‖ ≤ n) (ha : ∀ p, ‖a p‖ ≤ m)
    (hu : ∀ p, ‖u p - a p‖ ≤ ε * m) (hb : ∀ p, ‖v p - b p‖ ≤ ε * n)
    (h₁ : Integrable (pair u v) ρ) (h₂ : Integrable (pair a b) ρ) :
    cost ρ u v ≤ cost ρ a b + ρ.real Set.univ * (2 * ε * m * n) := by
  have h : Integrable (fun p => (pair a b p).re) ρ := h₂.re
  have g : Integrable (fun p => (pair u v p).re) ρ := h₁.re
  have k := integrable_const (μ := ρ) (2 * ε * m * n)
  have z := integral_mono g (h.add k)
    (fun p => cross_bound hm he (hv p) (ha p) (hu p) (hb p))
  simp only [Pi.add_apply] at z
  rw [integral_add h k, integral_const, smul_eq_mul] at z
  exact z

end Band
end FlagRecovery.Records
