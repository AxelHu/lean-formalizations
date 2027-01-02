module
public import TriplePrice.DeterminantDescent

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] {w : Value K} {P Q X Y : Matrix I I K}
    {M : A → Matrix I I K}

omit [Fintype I] [DecidableEq I] in
theorem Whole.scale {t : K} (h : Whole w X) (ht : t ∈ integers w) :
    Whole w (t • X) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact (integers w).mul_mem ht (h i j)

omit [Fintype I] [DecidableEq I] in
theorem replace_label {x y : K} (hy : y ≠ 0) (h : w.v x = w.v y)
    (T : Matrix I I K) : ∃ r ∈ integers w, x • T = r • (y • T) := by
  have h₀ := div_mul_cancel₀ x hy
  refine ⟨x/y,?_,by rw [smul_smul,h₀]⟩
  intro hn
  have h₁ := w.mul hn hy
  rw [h₀,h] at h₁
  linarith

variable [Fintype A]

/-- Composition may annihilate a label, retain it or move it to any
other label with an integral multiplier. Injectivity is unnecessary. -/
def Relabels (w : Value K) (M H : A → Matrix I I K) :=
  ∀ a, ∃ b, ∃ r ∈ integers w, H a = r • M b

theorem Witness.relabel (h : Witness w M P Q) {H : A → Matrix I I K}
    (g : Relabels w M H) : Whole w (Q⁻¹ * (∑ a, H a) * P) := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Whole.sum
  intro a
  obtain ⟨b,r,hr,he⟩ := g a
  rw [he,Matrix.mul_smul,Matrix.smul_mul]
  exact (h.entries b).scale hr

theorem Witness.source (h : Witness w M P Q)
    (g : Relabels w M (fun a => M a * X)) :
    Whole w (P⁻¹ * X * P) := by
  have hu : Whole w (Q⁻¹*(∑ a, M a)*P) := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact Whole.sum h.entries
  apply Whole.reflect hu h.unit h.value
  have hr := h.relabel g
  rw [← Matrix.sum_mul] at hr
  have he : P*(P⁻¹*X*P)=X*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv P (isUnit_iff_ne_zero.mpr h.src),
      Matrix.one_mul]
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.mul_assoc _ _ X]
  exact hr

theorem Witness.target (h : Witness w M P Q)
    (g : Relabels w M (fun a => Y * M a)) :
    Whole w (Q⁻¹ * Y * Q) := by
  let R := Q⁻¹*(∑ a, M a)*P
  have hu : Whole w R := by
    unfold R
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact Whole.sum h.entries
  have hr := h.relabel g
  rw [← Matrix.mul_sum] at hr
  let Z := Q⁻¹ * Y * Q
  have hb : Whole w (Z*R) := by
    unfold Z R
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,
        mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr h.dst),Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using hr
  have hh := hb.mul hu.adj
  rw [Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at hh
  intro i j hn
  have he : R.det * Z i j ∈ integers w := hh i j
  have hf := he (mul_ne_zero h.unit hn)
  rw [w.mul h.unit hn,h.value,zero_add] at hf
  exact hf

end TriplePrice.Profile.Orbit
