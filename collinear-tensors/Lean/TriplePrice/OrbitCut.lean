module
public import TriplePrice.IntegralOrbit

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K E : Type*} [Field K] [Field E]

def above (w : Value K) (x : I → K) (t : ℝ) :=
  ∀ i, x i ≠ 0 → t ≤ w.v (x i)

def cut (w : Value K) (D : A → Matrix I I K) (x : I → K) (t : ℝ) :=
  ∀ u, above w (word D u *ᵥ x) t

def Over (w : Value K) (v : Value E) (φ : K →+* E) :=
  ∀ x : K, x ≠ 0 → v.v (φ x) = w.v x

theorem preserves {w : Value K} {D : A → Matrix I I K} {x : I → K} {t : ℝ}
    (hx : cut w D x t) (a : A) : cut w D (D a *ᵥ x) t := by
  intro u
  rw [mulVec_mulVec]
  have h := hx (u ++ [a])
  rwa [append,show word D [a] = D a by simp [word]] at h

theorem largest {w : Value K} {D : A → Matrix I I K} {t : ℝ}
    (L : Set (I → K)) (h₀ : ∀ x ∈ L, above w x t)
    (hs : ∀ a x, x ∈ L → D a *ᵥ x ∈ L) : L ⊆ {x | cut w D x t} := by
  intro x hx u
  apply h₀
  induction u with
  | nil => simpa [word]
  | cons a u ih =>
    change (D a*word D u) *ᵥ x ∈ L
    rw [← mulVec_mulVec]
    exact hs _ _ ih

theorem base_change (D : A → Matrix I I K) {w : Value K} {v : Value E} {φ : K →+* E}
    (hv : Over w v φ) (x : I → K) (u : List A) (t : ℝ) :
    above w (word D u *ᵥ x) t ↔
      above v (word (fun a => (D a).map φ) u *ᵥ (φ ∘ x)) t := by
  have he : word (fun a => (D a).map φ) u *ᵥ (φ ∘ x) = φ ∘ (word D u *ᵥ x) := by
    rw [← map]
    funext i
    exact (φ.map_dotProduct ((word D u) i) x).symm
  rw [he]
  constructor
  · intro h i hn
    have hi : (word D u *ᵥ x) i ≠ 0 := by
      intro hi
      exact hn (by simp [hi])
    exact (h i hi).trans_eq (hv _ hi).symm
  intro h i hn
  rw [← hv _ hn]
  exact h i (fun hz => hn (φ.injective (by rw [map_zero]; exact hz)))

theorem finite_cut {W : Finset (List A)} {D : A → Matrix I I K}
    {w : Value K} {v : Value E} {φ : K →+* E} {P : Matrix I I E}
    (hW : Generates W I (integers v)) (hv : Over w v φ)
    (hs : Stable v (fun a => (D a).map φ) P) (x : I → K) (t : ℝ) :
    cut w D x t ↔ ∀ u : W, above w (word D u.val *ᵥ x) t := by
  refine ⟨fun h u => h u.val,?_⟩
  intro h u
  rw [base_change D hv]
  obtain ⟨c,hc,he⟩ := integral_words hW hs u
  intro i hn
  rw [← he,sum_mulVec,Finset.sum_apply] at hn ⊢
  obtain ⟨j,_,hj,hl⟩ := v.term _ _ hn
  rw [smul_mulVec,Pi.smul_apply,smul_eq_mul] at hj hl
  have h₁ := left_ne_zero_of_mul hj
  have h₂ := right_ne_zero_of_mul hj
  have h₃ := (base_change D hv x j.val t).mp (h j) i h₂
  rw [v.mul h₁ h₂] at hl
  exact (le_add_of_nonneg_of_le (hc _ h₁) h₃).trans hl

end TriplePrice.Profile.Orbit
