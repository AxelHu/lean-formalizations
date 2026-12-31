module

public import CommutingLifts.LieVerticesHigherLaws

/-!
# The cyclic line factor is independent of the primitive root
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Character

variable [IsDomain R]

/-- Any nontrivial character on the prime line supplies all choices
of p-th roots in the coefficient domain. -/
theorem contains (hp : (Fintype.card B).Prime) (ζ : B →* Rˣ) (hn : ζ ≠ 1)
    (τ : B →* Rˣ) (x : B) : ∃ b, τ x = ζ b := by
  let χ := (τ.comp (MonoidHom.fst B B)) * (ζ.comp (MonoidHom.snd B B))
  have he : vertical χ = ζ := MonoidHom.ext fun b => by simp [vertical,χ]
  have hv : vertical χ ≠ 1 := by rwa [he]
  have hg : ∀ b : B, b ^ Fintype.card B = 1 := fun _ => pow_card_eq_one
  refine ⟨horizontal χ hp hg hv x,?_⟩
  have h := factor χ hp hg hv x 1
  rw [he,mul_one] at h
  exact (show χ (x,1) = τ x by simp [χ]).symm.trans h

theorem q_dvd (hp : (Fintype.card B).Prime) (ζ : B →* Rˣ) (τ : B →* Rˣ)
    (s : B) (hs : Generates s) (hn : ζ s ≠ 1) : q ζ s ∣ q τ s := by
  obtain ⟨b,hb⟩ := contains hp ζ (fun h => hn (DFunLike.congr_fun h s)) τ s
  change q ζ s ∣ 1 - (τ s : R)
  rw [hb]
  exact q_divides ζ s hs b

end Character

open Cohomology.Adjacent

theorem multiples_le {u v : R} (h : u ∣ v) (A : Type) [AddCommGroup A] [Module R A] :
    multiples v (box R A) ≤ multiples u (box R A) := by
  obtain ⟨r,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  exact ⟨r • x,(mul_smul _ _ x).symm⟩

def sameFactor {u v : R} (h : u ∣ v) (k : v ∣ u) : Reduction u R ≃ₗ[R] Reduction v R := by
  have he := le_antisymm (multiples_le k R) (multiples_le h R)
  exact Submodule.quotEquivOfEq _ _ he

end
end CommutingLifts.LieVertices.Higher
