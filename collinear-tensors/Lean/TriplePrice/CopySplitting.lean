module
public import TriplePrice.CopyActions

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K B : Type*} [Field K] {w : Value K} {t : ℝ} {P R : Matrix I I K}

omit [Fintype I] [DecidableEq I] in
theorem sum_above [Fintype B] (z : B → I → K) (h : ∀ b, above w (z b) t) :
    above w (∑ b, z b) t := by
  intro i hn
  rw [Finset.sum_apply] at hn ⊢
  obtain ⟨b,_,hb,hl⟩ := w.term _ _ hn
  exact (h b i hb).trans hl

omit [DecidableEq I] in
theorem Whole.above {x : I → K} (h : Whole w R) (hx : above w x t) :
    above w (R *ᵥ x) t := by
  intro i hn
  change (∑ j, R i j * x j) ≠ 0 at hn
  obtain ⟨j,_,hj,hl⟩ := w.term _ _ hn
  have h₁ := left_ne_zero_of_mul hj
  have h₂ := right_ne_zero_of_mul hj
  rw [w.mul h₁ h₂] at hl
  exact (le_add_of_nonneg_of_le (h i j h₁) (hx j h₂)).trans hl

theorem invariant (hP : P.det ≠ 0) (hR : Whole w (P⁻¹*R*P))
    {x : I → K} (hx : above w (P⁻¹ *ᵥ x) t) : above w (P⁻¹ *ᵥ (R *ᵥ x)) t := by
  have h := hR.above hx
  rwa [mulVec_mulVec,Matrix.mul_assoc,mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
    Matrix.mul_one,← mulVec_mulVec] at h

variable {J N : B → Type*} [Fintype B] [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]
    [∀ b, Fintype (N b)]

/-- Rectangular inclusions and projections. We only need the displayed
section identities, even if the reconstruction uses redundant summands. -/
structure Copies (K I : Type*) [Field K] [Fintype I] [DecidableEq I] (J N : B → Type*)
    [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)] [∀ b, Fintype (N b)] where
  emb : ∀ b, N b → Matrix I (J b) K
  proj : ∀ b, N b → Matrix (J b) I K
  rep : ∀ b, N b
  section_eq : ∀ b, proj b (rep b) * emb b (rep b) = 1
  total : (∑ b, ∑ i, emb b i * proj b i) = 1

namespace Copies

variable (L : Copies K I J N)

def Compatible (w : Value K) (P : Matrix I I K) :=
  ∀ b i j, Whole w (P⁻¹ * (L.emb b i * L.proj b j) * P)

def tested (w : Value K) (P : Matrix I I K) (b : B) (x : J b → K) (t : ℝ) :=
  above w (P⁻¹ *ᵥ (L.emb b (L.rep b) *ᵥ x)) t

theorem split (hP : P.det ≠ 0) (h : L.Compatible w P) (x : I → K) (t : ℝ) :
    above w (P⁻¹ *ᵥ x) t ↔ ∀ b i, L.tested w P b (L.proj b i *ᵥ x) t := by
  constructor
  · intro hx b i
    unfold tested
    rw [mulVec_mulVec (M := L.emb b _)]
    exact invariant hP (h b _ i) hx
  intro hx
  have hh : ∀ b i, above w (P⁻¹ *ᵥ ((L.emb b i * L.proj b i) *ᵥ x)) t := by
    intro b i
    have h₁ := invariant hP (h b i (L.rep b)) (hx b i)
    rw [← mulVec_mulVec,mulVec_mulVec (M := L.proj b _),L.section_eq,one_mulVec,
        mulVec_mulVec (M := L.emb b i)] at h₁
    exact h₁
  have he : x = (∑ b, ∑ i, L.emb b i * L.proj b i) *ᵥ x := by rw [L.total,one_mulVec]
  rw [he]
  simp only [sum_mulVec,mulVec_sum]
  exact sum_above _ fun b => sum_above _ (hh b)

end Copies
end TriplePrice.Profile.Orbit
