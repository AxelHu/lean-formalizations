module
public import TriplePrice.CopySplitting

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K B : Type*} [Field K] {w : Value K} {P : Matrix I I K}
variable {J N : B → Type*} [Fintype B] [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]
    [∀ b, Fintype (N b)]

namespace Copies
variable (L : Copies K I J N)

def testMatrix (P : Matrix I I K) (b : B) := P⁻¹ * L.emb b (L.rep b)

theorem inject (hP : P.det ≠ 0) (b : B) :
    Function.Injective (L.testMatrix P b).mulVec := by
  have he (x : J b → K) :
      (L.proj b (L.rep b)*P) *ᵥ ((L.testMatrix P b) *ᵥ x) = x := by
    rw [testMatrix,mulVec_mulVec,Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hP),L.section_eq,one_mulVec]
  exact Function.LeftInverse.injective he

/-- One finite list per type of block, independent of the valuation. -/
theorem charts (S : Finset (Matrix I I K)) :
    ∃ T : ∀ b, Finset (Matrix (J b) (J b) K), ∀ P ∈ S, P.det ≠ 0 →
      ∀ w : Value K, L.Compatible w P →
      ∃ C : ∀ b, Matrix (J b) (J b) K, (∀ b, C b ∈ T b ∧ (C b).det ≠ 0) ∧
        ∀ x t, above w (P⁻¹ *ᵥ x) t ↔
          ∀ b i, above w (C b *ᵥ (L.proj b i *ᵥ x)) t := by
  classical
  let T (b : B) := S.biUnion (fun P =>
    univ.image fun f : J b → I => (L.testMatrix P b).submatrix f id)
  refine ⟨T,?_⟩
  intro P hmem hP w h
  choose f hf he using fun b => weighted_rows w (L.testMatrix P b) (L.inject hP b) (fun _ => 0)
  refine ⟨fun b => (L.testMatrix P b).submatrix (f b) id,
    fun b => ⟨mem_biUnion.mpr ⟨P,hmem,mem_image.mpr ⟨f b,mem_univ _,rfl⟩⟩,hf b⟩,?_⟩
  intro x t
  rw [L.split hP h]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro i
  have hi := he b (L.proj b i *ᵥ x) t
  simp only [add_zero] at hi
  unfold tested
  rw [mulVec_mulVec (M := P⁻¹)]
  exact hi

theorem same (hP : P.det ≠ 0) (h : L.Compatible w P) (b : B) (i j : N b)
    (hi : L.proj b i * L.emb b i = 1) (hj : L.proj b j * L.emb b j = 1)
    (x : J b → K) (t : ℝ) :
    above w (P⁻¹ *ᵥ (L.emb b i *ᵥ x)) t ↔ above w (P⁻¹ *ᵥ (L.emb b j *ᵥ x)) t := by
  constructor
  · intro hx
    have h₁ := invariant hP (h b j i) hx
    rwa [← mulVec_mulVec,mulVec_mulVec (M := L.proj b _),hi,one_mulVec] at h₁
  intro hx
  have h₁ := invariant hP (h b i j) hx
  rwa [← mulVec_mulVec,mulVec_mulVec (M := L.proj b _),hj,one_mulVec] at h₁

end Copies
end TriplePrice.Profile.Orbit
