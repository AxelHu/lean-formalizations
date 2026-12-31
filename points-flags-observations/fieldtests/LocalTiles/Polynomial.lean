import LocalTiles.Pattern

/-! # Polynomial sections and a uniform Lipschitz constant -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Polynomial

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d × Fin d) ℝ

def atMatrix (A : Mat d) := MvPolynomial.eval (fun ij : Fin d × Fin d ↦ A ij.1 ij.2)

def Polynomial (f : Mat d → Mat d) :=
  ∃ p : Matrix (Fin d) (Fin d) (Poly d), ∀ A : Mat d, ∀ i j, atMatrix A (p i j) = f A i j

variable {f g : Mat d → Mat d}

lemma coordinates (d : ℕ) : Polynomial (fun A : Mat d ↦ A) :=
  ⟨Matrix.of fun i j ↦ MvPolynomial.X (i,j),by simp [atMatrix]⟩

lemma constants (C : Mat d) : Polynomial (fun _ : Mat d ↦ C) :=
  ⟨Matrix.of fun i j ↦ MvPolynomial.C (C i j),by simp [atMatrix]⟩

lemma Polynomial.sub (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun A ↦ f A - g A) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,by simp [hp,hq]⟩

lemma Polynomial.mul (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun A ↦ f A * g A) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp [Matrix.mul_apply,map_sum,hp,hq]⟩

lemma Polynomial.mask (J : Pattern d) (hf : Polynomial f) :
    Polynomial (fun A ↦ blind J (f A)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨Matrix.of fun i j ↦ if j < i ∧ ¬J i j then p i j else 0,?_⟩
  intro A i j
  simp only [Matrix.of_apply,blind_at]
  split <;> simp [hp]

theorem sweeps (J : Pattern d) (n : ℕ) : Polynomial (fun A ↦ sweep J A n) := by
  induction n with
  | zero => exact constants _
  | succ n ih =>
    exact (constants 1).sub ((((coordinates d).sub (constants 1)).mul ih).mask J)

theorem polynomial (J : Pattern d) : Polynomial (project J) :=
  (coordinates d).mul (sweeps J d)

end Polynomial

section Growth

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

variable {R : ℝ}

def base (d : ℕ) (R : ℝ) := 1+(d:ℝ)*(R+1)

lemma one_base (d : ℕ) (h : 0 ≤ R) : 1 ≤ base d R :=
  le_add_of_nonneg_right (by positivity)

lemma d_base (d : ℕ) (h : 0 ≤ R) : (d:ℝ) ≤ base d R := by
  unfold base
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

lemma sub_norm (ha : ‖A‖ ≤ R) : ‖A-1‖ ≤ R+1 :=
  (norm_sub_le _ _).trans (add_le_add ha (one_bound _))

lemma sweep_bound (J : Pattern d) (ha : ‖A‖ ≤ R) (n : ℕ) :
    ‖sweep J A n‖ ≤ base d R ^ n := by
  have hr := (norm_nonneg _).trans ha
  induction n with
  | zero => simpa only [sweep,pow_zero] using one_bound d
  | succ n ih =>
    rw [sweep,adjust]
    have h := one_le_pow₀ (one_base d hr) (n := n)
    refine (norm_sub_le _ _).trans ((add_le_add (one_bound d)
      ((blind_bound _ _).trans (ChartMove.product _ _))).trans ?_)
    have hx := sub_norm ha
    refine (add_le_add h (show (d:ℝ) * ‖A-1‖ * ‖sweep J A n‖ ≤
        d*(R+1)*(base d R)^n by gcongr)).trans_eq ?_
    rw [pow_succ]
    conv_rhs => rhs; rw [base]
    ring

lemma project_bound (J : Pattern d) (ha : ‖A‖ ≤ R) :
    ‖project J A‖ ≤ base d R ^ (d+1) := by
  have hr := (norm_nonneg _).trans ha
  have h : (d:ℝ)*‖A‖ ≤ base d R := by
    unfold base
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hh : 0 ≤ base d R := zero_le_one.trans (one_base _ hr)
  exact (ChartMove.product _ _).trans ((mul_le_mul h (sweep_bound J ha d)
    (norm_nonneg _) hh).trans_eq (pow_succ' _ _).symm)

end Growth

section Continuity

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

variable {R : ℝ}

def amp (d : ℕ) (R : ℝ) (n : ℕ) := (2*base d R)^n

lemma amp_pos (d : ℕ) (hr : 0 ≤ R) (n : ℕ) : 0 < amp d R n := by
  have hb := zero_lt_one.trans_le (one_base d hr)
  unfold amp
  positivity

lemma product_error (ha : ‖A‖ ≤ R+1) (hr : 0 ≤ R) (ht : ‖V‖ ≤ base d R ^ n)
    (he : ‖T-V‖ ≤ amp d R n * ‖A-B‖) :
    ‖A*T - B*V‖ ≤ amp d R (n+1) * ‖A-B‖ := by
  have hg : 0 ≤ base d R := zero_le_one.trans (one_base _ hr)
  have hp : (d:ℝ) * ‖A‖ ≤ base d R :=
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)).trans (le_add_of_nonneg_left zero_le_one)
  have hq : ‖V‖ ≤ amp d R n :=
    ht.trans (pow_le_pow_left₀ hg (by linarith : base d R ≤ 2*base d R) n)
  rw [show A*T-B*V = A*(T-V)+(A-B)*V by rw [Matrix.mul_sub,Matrix.sub_mul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add ((ChartMove.product _ _).trans
    (mul_le_mul hp he (norm_nonneg _) hg)) ((ChartMove.product _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (d_base d hr) (norm_nonneg _))
      hq (norm_nonneg _) (by positivity)))).trans_eq ?_)
  unfold amp
  rw [pow_succ]
  ring

lemma sweep_error (J : Pattern d) (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R) (n : ℕ) :
    ‖sweep J A n - sweep J B n‖ ≤ amp d R n * ‖A-B‖ := by
  have hr := (norm_nonneg _).trans ha
  induction n with
  | zero => simp [sweep,amp]
  | succ n ih =>
    rw [sweep,sweep,adjust,adjust,norm_sub_rev (1-_) (1-_),sub_sub_sub_cancel_left,blind_sub]
    apply (blind_bound _ _).trans
    have hh := product_error (A := A-1) (B := B-1) (T := sweep J A n) (V := sweep J B n)
      (sub_norm ha) hr (sweep_bound J hb n)
    simpa only [sub_sub_sub_cancel_right] using (hh (by simpa only [sub_sub_sub_cancel_right] using ih))

theorem project_error (J : Pattern d) (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R) :
    ‖project J A - project J B‖ ≤ amp d R (d+1) * ‖A-B‖ :=
  product_error (ha.trans (le_add_of_nonneg_right zero_le_one)) ((norm_nonneg _).trans ha)
    (sweep_bound J hb d) (sweep_error J ha hb d)

end Continuity

end LocalTiles
end
