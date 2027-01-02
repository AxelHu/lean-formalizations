module
public import TriplePrice.CoefficientHeight
public import TriplePrice.FractionEnergy
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Rational Gauss bases restrict to split heights over the ground field

The only valuation hypothesis specific to the Gauss field is its defining
minimum on polynomials. We clear an actual rational matrix and produce a
finite, weight-independent set of square splitting maps over K.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Matrix MvPolynomial Function
open scoped Matrix

variable {I σ K E : Type*} [Field K] [Field E] [Algebra (MvPolynomial σ K) E]

def Gauss (w : Value K) (W : Value E) (ω : (σ →₀ ℕ) → ℝ) :=
  ∀ (p : MvPolynomial σ K), p ≠ 0 → ∀ c : ℝ,
    c ≤ W.v (algebraMap (MvPolynomial σ K) E p) ↔
      ∀ m, p.coeff m ≠ 0 → c ≤ w.v (p.coeff m) + ω m

def constants (σ E : Type*) [Field E] [Algebra (MvPolynomial σ K) E] (x : I → K) : I → E :=
  fun i => algebraMap (MvPolynomial σ K) E (C (x i))

variable [Fintype I] [DecidableEq I]

theorem restrict_gauss (σ K : Type*) [Field K] [Algebra (MvPolynomial σ K) E]
    [IsFractionRing (MvPolynomial σ K) E] (A : Matrix I I E) (hA : A.det ≠ 0) :
    ∃ S : Finset (Matrix I I K), ∀ (w : Value K) (W : Value E) (ω : (σ →₀ ℕ) → ℝ),
      Gauss w W ω → ∀ b : I → ℝ, ∃ B ∈ S, B.det ≠ 0 ∧ ∃ u : I → ℝ,
        ∀ (x : I → K) (c : ℝ),
          (∀ i, (A *ᵥ constants σ E x) i ≠ 0 →
             c ≤ W.v ((A *ᵥ constants σ E x) i) + b i) ↔
          ∀ j, (B *ᵥ x) j ≠ 0 → c ≤ w.v ((B *ᵥ x) j) + u j := by
  let φ := algebraMap (MvPolynomial σ K) E
  have hφ : Injective φ := IsFractionRing.injective _ _
  obtain ⟨a, ha, Y, hy⟩ := Descent.finite_clear (MvPolynomial σ K)
    (fun e : I × I => A e.1 e.2)
  let P := Matrix.of fun i j => Y (i, j)
  have hP (i j) : φ (P i j) = φ a * A i j := hy (i, j)
  have hd : φ a ≠ 0 := fun e => ha (hφ (e.trans (map_zero _).symm))
  have he (x : I → K) (i : I) :
      φ (polyRows P x i) = φ a * (A *ᵥ constants σ E x) i := by
    rw [polyRows, map_sum, mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hP]
    change φ (C (x j)) * (φ a * A i j) = φ a * (A i j * φ (C (x j)))
    ring
  have hinj : Injective (polyRows P) := by
    intro x y hxy
    have hm : A *ᵥ constants σ E x = A *ᵥ constants σ E y := by
      funext i
      apply mul_left_cancel₀ hd
      rw [← he, ← he, hxy]
    have hx := Matrix.mulVec_injective_of_det_ne_zero hA hm
    exact funext fun i => C_injective σ K (hφ (congrFun hx i))
  obtain ⟨S, hS⟩ := coefficient_split P hinj
  refine ⟨S, fun w W ω hG b => ?_⟩
  let α := fun (i : I) (m : σ →₀ ℕ) => ω m + b i - W.v (φ a)
  obtain ⟨B, hB, hn, u, hu⟩ := hS w α
  refine ⟨B, hB, hn, u, fun x c => ?_⟩
  rw [← hu]
  have hne (i : I) : polyRows P x i ≠ 0 ↔ (A *ᵥ constants σ E x) i ≠ 0 := by
    have hv : φ (polyRows P x i) = 0 ↔ polyRows P x i = 0 :=
      ⟨fun e => hφ (e.trans (map_zero _).symm), fun e => by rw [e, map_zero]⟩
    simp only [Ne, ← hv, he, mul_eq_zero, hd, false_or]
  have htest (i : I) (hi : polyRows P x i ≠ 0) :
      c ≤ W.v ((A *ᵥ constants σ E x) i) + b i ↔
        ∀ m, (polyRows P x i).coeff m ≠ 0 →
          c ≤ w.v ((polyRows P x i).coeff m) + α i m := by
    have hcost := W.mul hd ((hne i).mp hi)
    have hg := hG _ hi (c + W.v (φ a) - b i)
    rw [he, hcost] at hg
    constructor
    · intro hc m hm
      have hv := hg.mp (by linarith) m hm
      unfold α
      linarith
    · intro hc
      have hv := hg.mpr (by
        intro m hm
        have hf := hc m hm
        unfold α at hf
        linarith)
      linarith
  constructor
  · intro h i m hm
    have hi : polyRows P x i ≠ 0 := fun e => hm (by rw [e]; simp)
    exact (htest i hi).mp (h _ ((hne i).mp hi)) _ hm
  · intro h i hi
    exact (htest i ((hne i).mpr hi)).mpr (h i)

end TriplePrice.Profile
