import LettersAndProducts
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Block

/-! ### PhasePoly -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Polynomial closure, with no black box on closed subgroups. The
inductive description suffices for all real multivariate polynomials. -/

abbrev M := Mat ℝ

inductive EntryPoly : (M → ℝ) → Prop
  | const (c : ℝ) : EntryPoly (fun _ => c)
  | proj (i j : Fin 3) : EntryPoly (fun X => X i j)
  | add {f g} : EntryPoly f → EntryPoly g → EntryPoly (fun X => f X + g X)
  | mul {f g} : EntryPoly f → EntryPoly g → EntryPoly (fun X => f X * g X)

theorem poly_eval (p : MvPolynomial (Fin 3 × Fin 3) ℝ) :
    EntryPoly fun x => MvPolynomial.eval (fun ij => x ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact .const _
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X p x h => simp only [map_mul, MvPolynomial.eval_X]; exact h.mul (.proj _ _)

theorem EntryPoly.compose {f : M → ℝ} (h : EntryPoly f) {g : M → M}
    (hg : ∀ i j, EntryPoly fun x => g x i j) : EntryPoly fun x => f (g x) := by
  induction h with
  | const _ => exact .const _
  | proj _ _ => exact hg _ _
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

theorem EntryPoly.left {f : M → ℝ} (h : EntryPoly f) (y : M) :
    EntryPoly fun x => f (x*y) := by
  apply h.compose (g := fun x => x*y)
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((proj i 0).mul (const _)).add ((proj i 1).mul (const _))).add
    ((proj i 2).mul (const _))

theorem EntryPoly.right {f : M → ℝ} (h : EntryPoly f) (x : M) :
    EntryPoly fun y => f (x*y) := by
  apply h.compose (g := fun y => x*y)
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((const _).mul (proj 0 j)).add ((const _).mul (proj 1 j))).add
    ((const _).mul (proj 2 j))

theorem EntryPoly.cont {f : M → ℝ} (h : EntryPoly f) : Continuous f := by
  induction h with
  | const _ => exact continuous_const
  | proj i j => exact continuous_apply_apply i j
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

def Hull (S : Set M) (x : M) : Prop :=
  ∀ f, EntryPoly f → (∀ y ∈ S, f y = 0) → f x = 0

variable {S : Set M} {x y : M}

theorem Hull.contains (h : x ∈ S) : Hull S x := fun _ _ hz => hz _ h

theorem Hull.mul (hs : ∀ {a b}, a ∈ S → b ∈ S → a*b ∈ S)
    (hx : Hull S x) (hy : Hull S y) : Hull S (x*y) := by
  intro f hf hz
  exact hx _ (hf.left y) (fun a ha => hy _ (hf.right a) fun b hb => hz _ (hs ha hb))

theorem Hull.closed (S : Set M) : IsClosed {x | Hull S x} := by
  refine isClosed_of_closure_subset ?_
  intro x hx f hf hz
  have h : IsClosed {z | f z = 0} := isClosed_eq hf.cont continuous_const
  exact closure_minimal (s := {z | Hull S z}) (fun _ h' => h' _ hf hz) h hx

end PlaneWord
end

/-! ### PhaseInverse -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! A one-sided power sequence of invertible matrices already tests
inverses. An elementary proof via a finite rank kernel works for
polynomial functions of any degree. -/

theorem EntryPoly.factors {f : M → ℝ} (hf : EntryPoly f) :
    ∃ (ι : Type) (_ : Fintype ι) (u v : M → ι → ℝ),
      ∀ x y : M, f (x*y) = ∑ i, u x i * v y i := by
  induction hf with
  | const c => exact ⟨Unit, inferInstance, fun _ _ => c, fun _ _ => 1, by simp⟩
  | proj i j =>
    exact ⟨Fin 3, inferInstance, fun x k => x i k, fun y k => y k j,
      fun _ _ => Matrix.mul_apply ..⟩
  | add _ _ h k =>
    obtain ⟨ι, ti, u, v, h⟩ := h
    obtain ⟨κ, tk, a, b, k⟩ := k
    refine ⟨ι ⊕ κ, inferInstance, fun x => Sum.elim (u x) (a x),
      fun y => Sum.elim (v y) (b y), ?_⟩
    intro x y
    dsimp only
    rw [h, k, Fintype.sum_sum_type]
    rfl
  | mul _ _ h k =>
    obtain ⟨ι, ti, u, v, h⟩ := h
    obtain ⟨κ, tk, a, b, k⟩ := k
    refine ⟨ι × κ, inferInstance, fun x i => u x i.1 * a x i.2,
      fun y i => v y i.1 * b y i.2, ?_⟩
    intro x y
    dsimp only
    rw [h, k, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      mul_mul_mul_comm ..

theorem cancel_pow {x : M} (hx : IsUnit x.det) (n : ℕ) :
    x^n * x⁻¹^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ' x⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc x,
      Matrix.mul_nonsing_inv _ hx, Matrix.one_mul, ih]

theorem inverse_hull {S : Set M} {x : M} (hx : IsUnit x.det)
    (hp : ∀ n : ℕ, 0 < n → x^n ∈ S) : Hull S x⁻¹ := by
  intro f hf hz
  by_contra hn
  obtain ⟨ι, t, u, v, h⟩ := hf.factors
  let N := Fintype.card ι + 1
  let a : Fin N → M := fun i => x ^ (2 * i.val)
  let b : Fin N → M := fun j => x⁻¹ ^ (2 * j.val + 1)
  let U : Matrix (Fin N) ι ℝ := Matrix.of (fun i => u (a i))
  let V : Matrix ι (Fin N) ℝ := Matrix.of (fun k j => v (b j) k)
  have hv (i j) : (U * V) i j = f (a i * b j) := (h _ _).symm
  have hd : (U * V).BlockTriangular id := by
    intro i j hij
    have hi : j.val < i.val := hij
    rw [hv]
    dsimp only [a, b]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, 2*i.val = s + (2*j.val+1) :=
      ⟨2*i.val - (2*j.val+1), by omega⟩
    rw [hs, pow_add, Matrix.mul_assoc, cancel_pow hx, Matrix.mul_one]
    exact hz _ (hp s (by omega))
  have hdet : (U * V).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular hd]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hv]
    dsimp only [a, b]
    rw [pow_succ (x⁻¹), ← Matrix.mul_assoc, cancel_pow hx, Matrix.one_mul]
    exact hn
  have hh := Matrix.rank_of_isUnit (U * V)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  rw [hh, Fintype.card_fin] at hle
  exact (Nat.not_succ_le_self _ hle)

end PlaneWord
end

/-! ### PhaseMoments -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! If a finite atomic signed measure has zero power sums in each
degree, it integrates every test function to zero. This includes
lists of monomials with repeated values on the generator. -/

open Finset

theorem finite_tests {ι : Type} {r : ι → ℝ} (s : Finset ι) (a : ι → ℝ)
    (hz : ∀ n : ℕ, ∑ i ∈ s, a i * (r i)^n = 0) (F : ℝ → ℝ) :
    ∑ i ∈ s, a i * F (r i) = 0 := by
  induction s using Finset.induction_on generalizing a F with
  | empty => simp
  | @insert i s hi ih =>
    let b := fun j => a j * (r j - r i)
    let G := fun x => (F x - F (r i)) / (x - r i)
    have h : ∀ n : ℕ, ∑ j ∈ s, b j * r j ^ n = 0 := by
      intro n
      have e : ∑ j ∈ insert i s, b j * r j ^ n =
          (∑ j ∈ insert i s, a j * r j ^ (n+1)) -
            r i * (∑ j ∈ insert i s, a j * r j ^ n) := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        dsimp [b]
        ring
      rw [hz, hz, sum_insert hi] at e
      simpa [b] using e
    have e : ∑ j ∈ insert i s, a j * F (r j) =
        (∑ j ∈ insert i s, b j * G (r j)) +
          F (r i) * (∑ j ∈ insert i s, a j * r j ^ (0:ℕ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      dsimp [b, G]
      by_cases he : r j = r i
      · simp [he, mul_comm]
      rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
      ring
    rw [e, hz, sum_insert hi, ih b h G]
    simp [b]

theorem transfer {ι : Type} {r t a : ι → ℝ} [Fintype ι]
    (he : ∀ i j, r i = r j → t i = t j)
    (hz : ∀ n : ℕ, ∑ i, a i * (r i)^n = 0) :
    ∑ i, a i * t i = 0 := by
  let F : ℝ → ℝ := fun x => if h : ∃ i, r i = x then t h.choose else 0
  have hf (i) : F (r i) = t i := by
    have h : ∃ j, r j = r i := ⟨i, rfl⟩
    rw [show F (r i) = _ from dif_pos h]
    exact he _ _ h.choose_spec
  simpa only [hf] using finite_tests univ a hz F

end PlaneWord
end
