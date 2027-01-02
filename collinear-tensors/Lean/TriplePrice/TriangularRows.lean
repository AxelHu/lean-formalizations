module
public import TriplePrice.SliceBasis

/-!
# Row equivalence from a triangular span condition
Row coefficients belong to the free module on the row index set. We
produce an actual automorphism there, rather than identifying images.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finsupp Submodule

variable {R I M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def EquivalentRows (R : Type*) [CommRing R] {M I : Type*} [AddCommGroup M] [Module R M]
    (A B : I → M) : Prop :=
  ∃ e : (I →₀ R) ≃ₗ[R] (I →₀ R), ∀ x, linearCombination R A (e x) = linearCombination R B x

theorem EquivalentRows.symm {A B : I → M} (h : EquivalentRows R A B) : EquivalentRows R B A := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm, fun x => by rw [← he, LinearEquiv.apply_symm_apply]⟩

theorem EquivalentRows.trans {A B C : I → M} (h : EquivalentRows R A B)
    (g : EquivalentRows R B C) : EquivalentRows R A C := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨f.trans e, fun x => (he (f x)).trans (hf x)⟩

theorem triangular_change [Fintype I] (A B : I → M) (level : I → ℕ)
    (h : ∀ i, B i - A i ∈ span R (A '' {j | level j < level i})) :
    EquivalentRows R A B := by
  let v : I → I →₀ R := fun i => single i 1
  let L := linearCombination R A
  have hv (i : I) : L (v i) = A i := by simp [L,v]
  have hor (i : I) : B i - A i ∈ map L (span R (v '' {j | level j < level i})) := by
    rw [map_span, Set.image_image]
    simp only [hv]
    exact h i
  choose z hz he using fun i => mem_map.mp (hor i)
  let u (i : I) := v i + z i
  let g := linearCombination R u
  have hs : Function.Surjective g := by
    have hm : ∀ i, v i ∈ span R (Set.range u) := by
      suffices hh : ∀ b, ∀ i, level i = b → v i ∈ span R (Set.range u) from fun i => hh _ i rfl
      intro b
      induction b using Nat.strong_induction_on with
      | ind b ih =>
        intro i hi
        have hle : span R (v '' {j | level j < level i}) ≤ span R (Set.range u) := by
          apply span_le.mpr
          rintro _ ⟨j,hj,rfl⟩
          exact ih (level j) (lt_of_lt_of_eq hj hi) j rfl
        have hsub := (span R (Set.range u)).sub_mem
          (subset_span (Set.mem_range_self (f := u) i)) (hle (hz i))
        simpa only [u,add_sub_cancel_right] using hsub
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← top_le_iff]
    rw [← Finsupp.span_single_eq_top]
    apply span_le.mpr
    rintro _ ⟨i,c,rfl⟩
    simpa [v] using (span R (Set.range u)).smul_mem c (hm i)
  have hin := OrzechProperty.injective_of_surjective_endomorphism g hs
  have heq : L.comp g = linearCombination R B := by
    apply Finsupp.lhom_ext
    intro i c
    have hh : L (u i) = B i := by rw [show u i = v i + z i from rfl, map_add, hv, he i, add_sub_cancel]
    rw [LinearMap.comp_apply]
    unfold g
    rw [linearCombination_single, map_smul, hh, linearCombination_single]
  exact ⟨LinearEquiv.ofBijective g ⟨hin,hs⟩, fun x => DFunLike.congr_fun heq x⟩

end TriplePrice.Bier
