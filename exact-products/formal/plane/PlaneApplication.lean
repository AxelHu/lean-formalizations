import DiagonalPowers
import ElementaryLimits
import ProductInformation

/-! ### PhaseDense -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! The positive-determinant words after literal determinant
normalization test every entry polynomial on SL(3,ℝ). -/

def scale (b : Bool) := ((letter b).det ^ (1/(3:ℝ)))⁻¹

def unitLetter (b : Bool) := scale b • letter b

theorem unit_det (b : Bool) : (unitLetter b).det = 1 := by
  have h : ((letter b).det ^ (1/(3:ℝ))) ^ (3:ℕ) = (letter b).det := by
    rw [← Real.rpow_mul_natCast (positive b).le]
    norm_num
  rw [unitLetter, Matrix.det_smul, Fintype.card_fin, scale, inv_pow, h,
    inv_mul_cancel₀ (positive b).ne']

theorem letter_unit (b : Bool) : IsUnit (unitLetter b).det :=
  isUnit_iff_ne_zero.mpr (by rw [unit_det]; norm_num)

def unitProduct (w : List Bool) := (w.map unitLetter).prod

def semigroup : Set M := {X | ∃ w : List Bool, w ≠ [] ∧ unitProduct w = X}

theorem closed_products : Stable semigroup := by
  rintro _ _ ⟨v,hv,rfl⟩ ⟨w,_,rfl⟩
  exact ⟨v ++ w, by simp [hv], by simp [unitProduct]⟩

theorem powers (b : Bool) (n : ℕ) (hn : 0 < n) : (unitLetter b)^n ∈ semigroup := by
  refine ⟨List.replicate n b, ?_, by simp [unitProduct]⟩
  intro h
  have hl := congrArg List.length h
  simp [hn.ne'] at hl

theorem generator (b : Bool) : Hull semigroup (unitLetter b) :=
  Hull.contains ⟨[b], by simp, by simp [unitProduct]⟩

theorem inverse_generator (b : Bool) : Hull semigroup (unitLetter b)⁻¹ :=
  inverse_hull (letter_unit b) (powers b)

theorem diag_first : Matrix.diagonal (diag (scale false)) = unitLetter false := by
  rw [unitLetter, letter, base, ← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp [diag]

theorem has_torus : TorusIn semigroup := by
  apply torus (s := scale false) (by rw [diag_first, unit_det])
  intro n
  rw [diag_first]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := (generator false).mul closed_products (inverse_generator false)
    rw [pow_zero, ← Matrix.mul_nonsing_inv _ (letter_unit false)]
    exact h
  exact Hull.contains (powers false n hn)

theorem all_special (X : M) (hx : X.det = 1) : Hull semigroup X := by
  apply full closed_products has_torus (letter_unit true)
    (generator true) (inverse_generator true) _ X hx
  intro i j
  rw [unitLetter, projector_id (letter_unit true)]
  exact projector_nonzero i j

theorem dense (p : MvPolynomial (Fin 3 × Fin 3) ℝ)
    (hz : ∀ w : List Bool, w ≠ [] →
      MvPolynomial.eval (fun ij => unitProduct w ij.1 ij.2) p = 0)
    (X : M) (hx : X.det = 1) :
    MvPolynomial.eval (fun ij => X ij.1 ij.2) p = 0 := by
  apply all_special X hx _ (poly_eval p)
  rintro _ ⟨w,h,rfl⟩
  exact hz w h

end PlaneWord
end

/-! ### PhaseApplication -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! The normalized and unnormalized walks have identical projective
observations. The only input to the last implication consists of the
information identities for full and partial flags, given as hypotheses. -/

open Filter
open scoped Topology

theorem positive_scale (b : Bool) : 0 < scale b :=
  inv_pos.mpr (Real.rpow_pos_of_pos (positive b) _)

theorem rescale (w : List Bool) : ∃ c : ℝ, 0 < c ∧ unitProduct w = c • product w := by
  induction w with
  | nil => exact ⟨1, zero_lt_one, by simp [unitProduct, product]⟩
  | cons a w ih =>
    obtain ⟨c, hc, he⟩ := ih
    refine ⟨scale a * c, mul_pos (positive_scale a) hc, ?_⟩
    rw [show unitProduct (a :: w) = unitLetter a * unitProduct w from by simp [unitProduct],
      unitLetter, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, product_cons]

def scaledClass (w : List Bool) := (unitProduct w 0 0)⁻¹ • unitProduct w

theorem same_class (w : List Bool) : scaledClass w = projective w := by
  obtain ⟨c,hc,h⟩ := rescale w
  rw [scaledClass, h, Matrix.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, projective]

def scaledEntropy (p : ℝ) (n : ℕ) :=
  let read := fun w : Words n => scaledClass (List.ofFn w)
  ∑ m ∈ Finset.univ.image read, phi (∑ w : Words n, if m = read w then mass p w else 0)

theorem scaled_eq (p : ℝ) (n : ℕ) : scaledEntropy p n = entropy p n := by
  simp only [scaledEntropy, same_class, entropy, states, law, observed]
  rfl

theorem input {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    (∀ b, 0 < (letter b).det ∧ (unitLetter b).det = 1) ∧
    (∀ X : M, X.det = 1 → Hull semigroup X) ∧ Function.Injective projective ∧
    (∀ n, scaledEntropy p n = n * binary p) ∧
    Tendsto (fun n => scaledEntropy p n / n) atTop (𝓝 (binary p)) := by
  refine ⟨fun b => ⟨positive b, unit_det b⟩, all_special, class_injective, ?_, ?_⟩
  · exact fun n => (scaled_eq p n).trans (projective_entropy hp hu n)
  simpa only [scaled_eq] using rate hp hu

/-- These are scalar consequences of the two geometric theorems.
They are deliberately visible in the hypotheses. -/
theorem caps {p u v ht F V U : ℝ} (hp : 0 < p) (hu : p < 1) (hg : 0 < u) (hk : 0 < v)
    (hr : Tendsto (fun n => scaledEntropy p n / n) atTop (𝓝 ht))
    (hf : F = min ht (2*(u+v))) (hv : V = min F (u+2*v)) (hl : U = min F (2*u+v)) :
    F = min (binary p) (2*(u+v)) ∧ V = min (binary p) (u+2*v) ∧
      U = min (binary p) (2*u+v) ∧ (V = F ↔ binary p ≤ u+2*v) ∧
      (U = F ↔ binary p ≤ 2*u+v) := by
  have he := tendsto_nhds_unique hr (input hp hu).2.2.2.2
  have cut (C : ℝ) (h : C < 2*(u+v)) :
      min F C = min (binary p) C ∧ (min F C = F ↔ binary p ≤ C) := by
    rw [hf, he, min_assoc, min_eq_right h.le]
    constructor
    · rfl
    constructor
    · intro hc
      by_contra! hlt
      exact (lt_min hlt h).ne (by rwa [min_eq_right hlt.le] at hc)
    intro hc
    rw [min_eq_left hc, min_eq_left (hc.trans h.le)]
  have a := cut (u+2*v) (by linarith)
  have b := cut (2*u+v) (by linarith)
  rw [he] at hf
  rw [hv, hl]
  exact ⟨hf,a.1,b.1,a.2,b.2⟩

end PlaneWord
end
