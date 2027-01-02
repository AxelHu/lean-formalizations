module
public import TriplePrice.OrbitCut

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] {W : Finset (List A)}

def rows (W : Finset (List A)) (D : A → Matrix I I K) : Matrix (W × I) I K :=
  Matrix.of fun z j => word D z.1.val z.2 j

theorem rows_inj (h : [] ∈ W) (D : A → Matrix I I K) :
    Function.Injective (rows W D).mulVec := by
  intro x y he
  funext i
  have hh := congrFun he (⟨[],h⟩,i)
  change (word D [] *ᵥ x) i = (word D [] *ᵥ y) i at hh
  simpa [word] using hh

theorem frame_for (hW : [] ∈ W) (D : A → Matrix I I K) (w : Value K) :
    ∃ f : I → W × I,
      let C := (rows W D).submatrix f id
      C.det ≠ 0 ∧ ∀ x t,
        above w (C *ᵥ x) t ↔ ∀ u : W, above w (word D u.val *ᵥ x) t := by
  obtain ⟨f,hf,h⟩ := weighted_rows w (rows W D) (rows_inj hW D) (fun _ => 0)
  refine ⟨f,hf,?_⟩
  intro x t
  have h₁ := (h x t).symm
  simp only [add_zero] at h₁
  apply h₁.trans
  constructor
  · exact fun hx u i => hx (u,i)
  rintro hx ⟨u,i⟩
  exact hx u i

theorem conjugate {D : A → Matrix I I K} {w : Value K} {C : Matrix I I K} (hc : C.det ≠ 0)
    (hx : ∀ x t, above w (C *ᵥ x) t ↔ cut w D x t) : Stable w D C⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hc
  refine ⟨left_ne_zero_of_mul (show (C⁻¹).det*C.det ≠ 0 by
    rw [det_nonsing_inv_mul_det C hu]; exact one_ne_zero),?_⟩
  intro a i j
  have h₀ : above w (C *ᵥ (C⁻¹).col j) 0 := by
    rw [← col_mul_eq_mulVec_col,mul_nonsing_inv C hu]
    intro l hl
    rw [col_apply,Matrix.one_apply] at hl ⊢
    split at hl
    · rename_i he
      simp [he,w.one]
    exact (hl rfl).elim
  have h₁ := (hx _ _).mpr (preserves ((hx _ _).mp h₀) a)
  rw [mulVec_mulVec,← col_mul_eq_mulVec_col] at h₁
  rw [nonsing_inv_nonsing_inv C hu]
  exact h₁ i

universe l

/-- The finite matrices can be fixed before choosing any valuation. A
single selected frame then works simultaneously for all extension witnesses.
Its zero cut is the largest invariant subset of the standard lattice. -/
theorem descent [Finite A] (D : A → Matrix I I K) :
    ∃ S : Finset (Matrix I I K), ∀ w : Value K, ∃ C ∈ S, C.det ≠ 0 ∧
      ∀ {E : Type l} [Field E] (v : Value E) (φ : K →+* E),
        Over w v φ → ∀ P : Matrix I I E, Stable v (fun a => (D a).map φ) P →
          Stable w D C⁻¹ ∧ ∀ x t, above w (C *ᵥ x) t ↔ cut w D x t := by
  classical
  obtain ⟨W,h₀,hW⟩ := universal.{_,_,l} A I
  refine ⟨univ.image (fun f : I → W × I => (rows W D).submatrix f id),?_⟩
  intro w
  obtain ⟨f,hf,h⟩ := frame_for h₀ D w
  refine ⟨_,mem_image.mpr ⟨f,mem_univ _,rfl⟩,hf,?_⟩
  intro E _ v φ hv P hP
  have he (x t) := (h x t).trans ((finite_cut (W := W) (D := D)
    (hW (R := integers v)) hv hP x t).symm)
  exact ⟨conjugate hf he,he⟩

end TriplePrice.Profile.Orbit
