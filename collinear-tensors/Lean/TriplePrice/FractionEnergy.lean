module
public import TriplePrice.JointAttainment
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-!
# Fractional matrices

All field energies are computed on a genuine integral multiple. We prove
that the result is independent of that multiple via the individual minors.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open Matrix Fintype

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable {m n : Type}

theorem cap_scaled (w : Cost R) (M : Matrix m n R) (c b : ℝ) {a : R} (ha : a ≠ 0) :
    Cap w (a • M) (c + w.val a) b ↔ Cap w M c b := by
  have he {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → m) (t : ι → n) :
      ((a • M).submatrix s t).det = a ^ card ι * (M.submatrix s t).det :=
    det_smul _ _
  constructor
  · intro h ι _ _ s t hn
    have hu : ((a • M).submatrix s t).det ≠ 0 := by
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ ha) hn
    have ht := h s t hu
    rw [he, w.mul _ _ (pow_ne_zero _ ha) hn, w.pow ha] at ht
    linarith
  · intro h ι _ _ s t hn
    rw [he] at hn ⊢
    have hv := right_ne_zero_of_mul hn
    rw [w.mul _ _ (pow_ne_zero _ ha) hv, w.pow ha]
    linarith [h s t hv]

variable (R) [Algebra R K] [IsFractionRing R K]

/-- An honest common denominator, with no normalization convention. -/
structure Model (M : Matrix m n K) where
  a : R
  nz : a ≠ 0
  N : Matrix m n R
  eqn : N.map (algebraMap R K) = algebraMap R K a • M

theorem finite_clear {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ a : R, a ≠ 0 ∧ ∃ y : ι → R, ∀ i, algebraMap R K (y i) = algebraMap R K a * x i := by
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  have hb (i : ι) : ∃ y : R, algebraMap R K y = algebraMap R K a.val * x i := by
    obtain ⟨z, hz⟩ := ha i
    exact ⟨z, hz.trans (Algebra.smul_def ..)⟩
  choose y hy using hb
  exact ⟨a.val, nonZeroDivisors.ne_zero a.property, y, hy⟩

variable [Fintype m] [Fintype n]

theorem has_model (M : Matrix m n K) : Nonempty (Model R M) := by
  obtain ⟨a, ha, y, hy⟩ := finite_clear R (fun e : m × n => M e.1 e.2)
  exact ⟨⟨a, ha, of (fun i j => y (i, j)), Matrix.ext fun i j => hy (i, j)⟩⟩

variable {R} {M : Matrix m n K}

omit [Fintype m] [Fintype n] [IsDomain R] in
theorem Model.cross (P Q : Model R M) : Q.a • P.N = P.a • Q.N := by
  ext i j
  apply IsFractionRing.injective R K
  have hp : algebraMap R K (P.N i j) = algebraMap R K P.a * M i j :=
    congrArg (fun A => A i j) P.eqn
  have hq : algebraMap R K (Q.N i j) = algebraMap R K Q.a * M i j :=
    congrArg (fun A => A i j) Q.eqn
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hp, hq]
  exact mul_left_comm _ _ _

variable [ValuationRing R]

def Model.spectrum (P : Model R M) (w : Cost R) : (presentation P.N).I → ℝ :=
  fun i => values w P.N i - w.val P.a

omit [IsFractionRing R K] in
theorem Model.bound (P : Model R M) (w : Cost R) (c b : ℝ) :
    energy (P.spectrum w) c ≤ b ↔ Cap w P.N (c + w.val P.a) b := by
  rw [cap_iff_energy]
  have he : energy (P.spectrum w) c = energy (values w P.N) (c + w.val P.a) := by
    unfold energy spectrum
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  rw [he]

theorem Model.independent (P Q : Model R M) (w : Cost R) (c : ℝ) :
    energy (P.spectrum w) c = energy (Q.spectrum w) c := by
  apply eq_of_forall_ge_iff
  intro b
  rw [P.bound, Q.bound, ← cap_scaled w P.N _ _ Q.nz, ← cap_scaled w Q.N _ _ P.nz,
    P.cross Q, add_right_comm c]

def fieldValues (w : Cost R) (M : Matrix m n K) :=
  (Classical.choice (has_model R M)).spectrum w

theorem Model.evaluate (P : Model R M) (w : Cost R) (c : ℝ) :
    energy (fieldValues w M) c = energy (values w P.N) (c + w.val P.a) := by
  unfold fieldValues
  rw [Model.independent _ P]
  exact eq_of_forall_ge_iff fun b => by rw [P.bound, cap_iff_energy]

end TriplePrice.Descent
