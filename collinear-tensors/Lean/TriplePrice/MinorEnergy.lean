module
public import TriplePrice.MinorContent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Matrix energies cut out by minors

We use real additive values only on nonzero elements. On a valuation ring
the ultrametric estimate follows from divisibility and nonnegativity.
A cap b means that every k-minor has value at least k*c - b, including k=0.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open Matrix Fintype

variable {R S : Type*} [CommRing R] [CommRing S]

structure Cost (R : Type*) [CommRing R] where
  val : R → ℝ
  nonneg : ∀ x, x ≠ 0 → 0 ≤ val x
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y

variable {m n : Type*} {c b : ℝ}

def Cap (w : Cost R) (M : Matrix m n R) (c b : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → m) (t : ι → n),
    (M.submatrix s t).det ≠ 0 → card ι * c - w.val (M.submatrix s t).det ≤ b

theorem Cost.dvd (w : Cost R) {a b : R} (hb : b ≠ 0) (h : a ∣ b) : w.val a ≤ w.val b := by
  obtain ⟨d, rfl⟩ := h
  have hd : d ≠ 0 := right_ne_zero_of_mul hb
  rw [w.mul _ _ (left_ne_zero_of_mul hb) hd]
  exact le_add_of_nonneg_right (w.nonneg _ hd)

variable [IsDomain R]

theorem Cost.one (w : Cost R) : w.val 1 = 0 := by
  have h := w.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem Cost.pow (w : Cost R) {x : R} (hx : x ≠ 0) (f : ℕ) :
    w.val (x ^ f) = f * w.val x := by
  induction f with
  | zero => simp [w.one]
  | succ f ih =>
    rw [pow_succ, w.mul _ _ (pow_ne_zero f hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem Cost.prod (w : Cost R) {ι : Type*} [Fintype ι] (x : ι → R) (hx : ∀ i, x i ≠ 0) :
    w.val (∏ i, x i) = ∑ i, w.val (x i) := by
  classical
  suffices h : ∀ s : Finset ι, w.val (∏ i ∈ s, x i) = ∑ i ∈ s, w.val (x i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, w.mul _ _ (hx i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hx j), ih]

theorem Cap.nonneg {w : Cost R} {M : Matrix m n R} (h : Cap w M c b) : 0 ≤ b := by
  simpa [w.one] using h (Fin.elim0 : Fin 0 → m) (Fin.elim0 : Fin 0 → n) (by simp)

theorem Cost.lower_sum [ValuationRing R] (w : Cost R)
    {ι : Type*} [Fintype ι] (x : ι → R) {a : ℝ}
    (h : ∀ i, x i ≠ 0 → a ≤ w.val (x i)) (hne : ∑ i, x i ≠ 0) :
    a ≤ w.val (∑ i, x i) := by
  classical
  have hn : Nonempty ι := by
    by_contra! he
    exact hne (by simp)
  obtain ⟨i, _, hi⟩ := least_factor x Finset.univ Finset.univ_nonempty
  have hd : x i ∣ ∑ j, x j := Finset.dvd_sum hi
  have hx : x i ≠ 0 := fun e => hne (zero_dvd_iff.mp (e ▸ hd))
  exact (h i hx).trans (w.dvd hne hd)

omit [IsDomain R] in
/-- A single divisibility bound in the comparison valuation ring suffices.
Only the nonzero elements used in the comparison need preserve their values. -/
theorem Cost.expanded [IsDomain S] (w : Cost R) (w' : Cost S)
    (h : R →+* S) (hv : ∀ a, h a ≠ 0 → w'.val (h a) = w.val a)
    {a : R} {z : S} (hz : z ≠ 0) {k f : ℕ} (hf : 0 < f) (hd : h a ∣ z ^ f)
    (he : a ≠ 0 → (k : ℝ) * f * c - w.val a ≤ b) :
    (k : ℝ) * c - w'.val z ≤ b / f := by
  have hz' := pow_ne_zero f hz
  have ha : h a ≠ 0 := fun e => hz' (zero_dvd_iff.mp (e ▸ hd))
  have ha' : a ≠ 0 := fun e => ha (by rw [e, map_zero])
  have hle := w'.dvd hz' hd
  rw [hv _ ha, w'.pow hz] at hle
  rw [le_div_iff₀ (Nat.cast_pos.mpr hf)]
  linarith [he ha']

end TriplePrice.Descent
