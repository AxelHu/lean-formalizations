module
public import TriplePrice.MarkedExchange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fintype

/-!
# Augmenting a physical matrix with standard columns

A determinant of a frame in [I | A] is, up to sign, a minor of A. The
unused standard labels specify exactly the rows selected in that minor.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Finset Matrix Function

variable {K ι J : Type*} [Field K]

theorem Value.one (w : Value K) : w.v 1 = 0 := by
  have h := w.mul (a := 1) (b := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem Value.neg (w : Value K) {x : K} (hx : x ≠ 0) : w.v (-x) = w.v x := by
  have h := w.mul (a := -1) (b := -1) (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg, one_mul, w.one] at h
  have ha := w.mul (a := -1) (neg_ne_zero.mpr one_ne_zero) hx
  rw [neg_one_mul] at ha
  linarith

def mark : ι ⊕ J → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def charge (b : ι → ℝ) : ι ⊕ J → ℝ := Sum.elim b (fun _ => 0)

variable [DecidableEq ι]

def complete (s : Finset ι) (c : ↥s → J) (i : ι) : ι ⊕ J :=
  if h : i ∈ s then Sum.inr (c ⟨i,h⟩) else Sum.inl i

def augment (A : Matrix ι J K) : Matrix ι (ι ⊕ J) K :=
  Matrix.fromCols 1 A

variable [Fintype ι]

theorem complete_level (s : Finset ι) (c : ↥s → J) :
    level mark (complete s c) = s.card := by
  have he (i : ι) : mark (complete s c i) = if i ∈ s then 1 else 0 := by
    by_cases hi : i ∈ s <;> simp [complete, hi, mark]
  simp [level, he]

theorem complete_charge (s : Finset ι) (c : ↥s → J) (b : ι → ℝ) :
    (∑ i, charge b (complete s c i)) + ∑ i ∈ s, b i = ∑ i, b i := by
  have hs : (∑ i ∈ s, b i) = ∑ i, if i ∈ s then b i else 0 := by
    rw [← sum_filter]
    simp
  rw [hs, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [complete, h, charge]

theorem same_det {n : Type*} (B : Matrix n n K)
    (d e : DecidableEq n) (f g : Fintype n) :
    @Matrix.det n d f K _ B = @Matrix.det n e g K _ B := by
  rw [Subsingleton.elim d e, Subsingleton.elim f g]

theorem complete_det (A : Matrix ι J K) (s : Finset ι) (c : ↥s → J) :
    (frame (augment A) (complete s c)).det = (A.submatrix Subtype.val c).det := by
  let M := frame (augment A) (complete s c)
  have he (i j : ι) (hj : j ∉ s) : M i j = if i = j then 1 else 0 := by
    simp [M, frame, complete, augment, hj, Matrix.one_apply]
  have h₁ : M.toBlock (· ∈ s) (· ∈ s) = A.submatrix Subtype.val c := by
    ext i j
    change M i.val j.val = A i.val (c j)
    simp [M, frame, complete, augment, j.property]
  have h₂ : M.toBlock (· ∉ s) (· ∉ s) = 1 := by
    ext i j
    change M i.val j.val = _
    simp [he _ _ j.property, Matrix.one_apply, Subtype.ext_iff]
  have h₃ : ∀ i ∈ s, ∀ j ∉ s, M i j = 0 := by
    intro i hi j hj
    rw [he i j hj, ite_eq_right (by rintro rfl; exact hj hi)]
  rw [twoBlockTriangular_det' M (· ∈ s) h₃, h₁, h₂, det_one, mul_one]
  apply same_det

theorem complete_permutation {f : ι → ι ⊕ J} (hf : Injective f) :
    ∃ (π : Equiv.Perm ι) (s : Finset ι) (c : ↥s → J), f ∘ π = complete s c := by
  classical
  let D := {e : ι × ι // f e.1 = Sum.inl e.2}
  have h₁ : Injective (fun e : D => e.val.2) := by
    intro e a h
    have h' : e.val.1 = a.val.1 := hf (e.property.trans ((congrArg Sum.inl h).trans a.property.symm))
    exact Subtype.ext (Prod.ext h' h)
  have h₂ : Injective (fun e : D => e.val.1) := by
    intro e a h
    have h' : e.val.2 = a.val.2 := Sum.inl.inj
      (e.property.symm.trans ((congrArg f h).trans a.property))
    exact Subtype.ext (Prod.ext h h')
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ h₁ h₂
  let s := univ.filter fun i => ∃ j, f (π i) = Sum.inr j
  have hs (i : ↥s) : ∃ j, f (π i.val) = Sum.inr j := (mem_filter.mp i.property).2
  choose c hc using hs
  refine ⟨π, s, c, funext fun i => ?_⟩
  by_cases h : i ∈ s
  · rw [Function.comp_apply, complete, dite_eq_left h]
    exact hc ⟨i,h⟩
  · rw [Function.comp_apply, complete, dite_eq_right h]
    cases e : f (π i) with
    | inl j =>
      have he : π j = π i := hπ ⟨(π i, j),e⟩
      rw [π.injective he]
    | inr j => exact (h (mem_filter.mpr ⟨mem_univ _, j, e⟩)).elim

end TriplePrice.Profile
