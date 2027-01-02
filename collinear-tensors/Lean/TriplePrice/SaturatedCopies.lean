module
public import TriplePrice.SharedCopies

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K B : Type*} [Field K] {w : Value K} {P : Matrix I I K}
variable {J N : B → Type*} [Fintype B] [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]
    [∀ b, Fintype (N b)]


variable {G : Type*} {H R : G → Type*} [Fintype G] [∀ g, Fintype (H g)]
    [∀ g, DecidableEq (H g)] [∀ g, Fintype (R g)] [Fintype A]

def Copies.Reads (L : Copies K I J N) (w : Value K) (P : Matrix I I K)
    (T : ∀ b, Finset (Matrix (J b) (J b) K)) :=
  ∃ C : ∀ b, Matrix (J b) (J b) K, (∀ b, C b ∈ T b ∧ (C b).det ≠ 0) ∧
    ∀ x t, above w (P⁻¹ *ᵥ x) t ↔ ∀ b i, above w (C b *ᵥ (L.proj b i *ᵥ x)) t

universe l

/-- Finite splitting tables for all source and target types. An extension
need only supply an unstructured pair of lattices at determinant equality. -/
theorem replicated (L : Copies K I J N) (Y : Copies K I H R)
    (M : A → Matrix I I K) (hc : (∑ a, M a).det ≠ 0) :
    ∃ (S : ∀ b, Finset (Matrix (J b) (J b) K)) (T : ∀ g, Finset (Matrix (H g) (H g) K)),
    ∀ w : Value K,
      (∀ b i j, Relabels w M fun a => M a * (L.emb b i * L.proj b j)) →
      (∀ g i j, Relabels w M fun a => (Y.emb g i * Y.proj g j) * M a) →
      ∀ {E : Type l} [Field E] (v : Value E) (φ : K →+* E), Over w v φ →
      ∀ P' Q' : Matrix I I E, Witness v (fun a => (M a).map φ) P' Q' →
      ∃ P Q, Witness w M P Q ∧ L.Reads w P S ∧ Y.Reads w Q T := by
  classical
  obtain ⟨F,hF⟩ := unweighted.{l} M hc
  obtain ⟨S,hS⟩ := L.charts F
  obtain ⟨T,hT⟩ := Y.charts (F.image fun P => (∑ a, M a)*P)
  refine ⟨S,T,?_⟩
  intro w hl hy E _ v φ hv P' Q' h
  obtain ⟨P,hp,hn,hu⟩ := hF w
  have h₀ := (hu v φ hv P' Q' h).1
  exact ⟨P,_,h₀,hS P hp hn w (fun b i j => h₀.source (hl b i j)),
    hT _ (mem_image.mpr ⟨P,hp,rfl⟩) h₀.dst w (fun g i j => h₀.target (hy g i j))⟩

end TriplePrice.Profile.Orbit
