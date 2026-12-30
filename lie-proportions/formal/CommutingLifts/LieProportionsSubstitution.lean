module
public import CommutingLifts.LieProportionsPlace

/-!
# All linear substitutions, including over finite fields, and the content subspaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra Module Submodule

variable {K A B C : Type} [Field K] {n : ℕ}

def permute (A : Type) (g : Perms n) : Equiv.Perm (Fin n → A) :=
  g.symm.arrowCongr (Equiv.refl _)

theorem on_perm (g : Perms n) (t : Tensors K A n) (w : Fin n → A) :
    place A (of K _ g) t w = t (w ∘ g.symm) := by
  have h : place A (of K _ g) = Finsupp.lmapDomain K K (permute A g) := by
    apply tensor_ext
    intro u
    rw [on_word, sub_perm, basisWord, basisWord, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [h, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]
  rfl

/-- Tensor power of a matrix, in row-input convention. -/
def tensor [Fintype B] (f : A → B → K) : Tensors K A n →ₗ[K] Tensors K B n :=
  Finsupp.linearCombination K (fun w => Finsupp.equivFunOnFinite.symm
    (fun v => ∏ i, f (w i) (v i)))

theorem tensor_coeff [Fintype B] (f : A → B → K) (w : Fin n → A) (v : Fin n → B) :
    tensor f (basisWord K w) v = ∏ i, f (w i) (v i) := by
  rw [tensor, basisWord, Finsupp.linearCombination_single, one_smul]
  exact congrFun ((Finsupp.equivFunOnFinite (α := Fin n → B) (M := K)).apply_symm_apply
    (fun u => ∏ i, f (w i) (u i))) v

theorem natural_matrix [Fintype B] (a : Regular K n) (f : A → B → K) :
    (tensor f).comp (place A a) = (place B a).comp (tensor f) := by
  apply tensor_ext
  intro w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, on_word]
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [sub_perm]
    apply Finsupp.ext
    intro v
    rw [on_perm, tensor_coeff, tensor_coeff, ← Equiv.prod_comp g (fun i => f (w i) ((v ∘ g.symm) i))]
    simp only [Function.comp_apply, g.symm_apply_apply]
  | add a b ha hb =>
    have h : place B (a + b) = place B a + place B b := by
      apply tensor_ext
      intro v
      rw [LinearMap.add_apply, on_word, on_word, on_word, map_add]
    rw [h, LinearMap.add_apply, map_add, map_add, ha, hb]
  | smul r a ha =>
    have h : place B (r • a) = r • place B a := by
      apply tensor_ext
      intro v
      rw [LinearMap.smul_apply, on_word, on_word, map_smul]
    rw [h, LinearMap.smul_apply, map_smul, map_smul, ha]

def content (w : Fin n → A) (a : A) : ℕ := ∑ i, if w i = a then 1 else 0

theorem content_perm (w : Fin n → A) (g : Perms n) :
    content (w ∘ g) = content w :=
  funext fun a => Equiv.sum_comp g (fun i => if w i = a then 1 else 0)

def letters (w : Fin n → A) := univ.image w

theorem letters_perm (w : Fin n → A) (g : Perms n) :
    letters (w ∘ g) = letters w := by
  unfold letters
  rw [← Finset.image_image, Finset.image_univ_of_surjective g.surjective]

def sector (K : Type) [Field K] (Q : (Fin n → A) → Prop) : Submodule K (Tensors K A n) :=
  span K (basisWord K '' {w | Q w})

theorem on_sector (a : Regular K n) (Q : (Fin n → A) → Prop)
    (h : ∀ w, Q w → ∀ g : Perms n, Q (w ∘ g)) {v : Tensors K A n} (hv : v ∈ sector K Q) :
    place A a v ∈ sector K Q := by
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    rw [on_word]
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [sub_perm]
      exact subset_span ⟨w ∘ g, h w hw g, rfl⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a ha => rw [map_smul]; exact smul_mem _ _ ha
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact smul_mem _ _ hx

def weight (K : Type) [Field K] (n : ℕ) (α : A → ℕ) :=
  sector K (fun w : Fin n → A => content w = α)

theorem on_weight (a : Regular K n) (α : A → ℕ) {v : Tensors K A n} (hv : v ∈ weight K n α) :
    place A a v ∈ weight K n α :=
  on_sector a (fun w => content w = α) (fun w h g => (content_perm w g).trans h) hv

end Place

end LieProportions

end
end CommutingLifts
