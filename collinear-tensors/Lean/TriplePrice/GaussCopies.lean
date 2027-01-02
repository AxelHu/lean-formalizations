module
public import TriplePrice.SaturatedCopies
public import TriplePrice.FiniteReturn

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {E B : Type*} [Field E]
variable {J N : B → Type*} [Fintype B] [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]
    [∀ b, Fintype (N b)]


variable {G : Type*} {H R : G → Type*} [Fintype G] [∀ g, Fintype (H g)]
    [∀ g, DecidableEq (H g)] [∀ g, Fintype (R g)] [Fintype A]

universe l

/-- One finite table of ground matrices for each repeated source. It
precedes the Gauss monomial weights, the larger field and all shifts. -/
theorem gauss_copies (σ K : Type*) [Field K] [Algebra (MvPolynomial σ K) E]
    [IsFractionRing (MvPolynomial σ K) E] (L : Copies E I J N) (Y : Copies E I H R)
    (M : A → Matrix I I E) (hc : (∑ a, M a).det ≠ 0) :
    ∃ (S : ∀ b, Finset (Matrix (J b) (J b) K)) (T : ∀ g, Finset (Matrix (H g) (H g) E)),
      ∀ (w : Value K) (W : Value E) (ω : (σ →₀ ℕ) → ℝ), Gauss w W ω →
      (∀ b i j, Relabels W M fun a => M a * (L.emb b i * L.proj b j)) →
      (∀ g i j, Relabels W M fun a => (Y.emb g i * Y.proj g j) * M a) →
      ∀ {U : Type l} [Field U] (v : Value U) (φ : E →+* U), Over W v φ →
      ∀ P' Q' : Matrix I I U, Witness v (fun a => (M a).map φ) P' Q' →
      ∃ P Q, Witness W M P Q ∧ Y.Reads W Q T ∧
        ∃ C : ∀ b, Matrix (J b) (J b) E, (∀ b, (C b).det ≠ 0) ∧
        (∀ x t, above W (P⁻¹ *ᵥ x) t ↔ ∀ b i, above W (C b *ᵥ (L.proj b i *ᵥ x)) t) ∧
        ∀ Z : ∀ b, Chart E (J b), (∀ b, (Z b).C = C b) →
          ∃ X : ∀ b, Chart K (J b), ∀ b, (X b).C ∈ S b ∧ Restricts σ w W (Z b) (X b) := by
  obtain ⟨F,T,h⟩ := replicated.{l} L Y M hc
  choose S hs using fun b => ground_table σ K (F b)
  refine ⟨S,T,?_⟩
  intro w W ω hg hl hy U _ v φ hv P' Q' hW
  obtain ⟨P,Q,hw,⟨C,hc',he⟩,ht⟩ := h W hl hy v φ hv P' Q' hW
  refine ⟨P,Q,hw,ht,C,fun b => (hc' b).2,he,?_⟩
  intro Z hz
  exact Classical.axiomOfChoice fun b =>
    hs b w W ω hg (Z b) (by rw [hz];exact (hc' b).1)

end TriplePrice.Profile.Orbit
