module
public import CommutingLifts.LieProportionsTensorWords

/-!
# Recovering labelled left ideals from word spaces without polarization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module Split MonoidAlgebra

variable {K A : Type} [Field K] {n : ℕ}

theorem space_rank (A : Type) (a : Regular K n) :
    finrank K (space A a) = tensorRank A a := by
  rw [space,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (pack (K := K) (A := A) (n := n)) pack_injective (place A a).range).finrank_eq.symm

theorem finite_space (A : Type) [Fintype A] (a : Regular K n) :
    Module.Finite K (space A a) := inferInstanceAs
      (Module.Finite K (pack.comp (place A a)).range)

theorem space_le {a b : Regular K n} (h : b ∈ principal a) :
    space A b ≤ space A a := by
  rw [space,space,LinearMap.range_comp,LinearMap.range_comp]
  exact Submodule.map_mono (lie_inclusion h)

def pick (K : Type) [Field K] (w : Fin n → Fin n) : Regular K n :=
  if h : Function.Bijective w then of K _ (Equiv.ofBijective w h) else 0

def labels (K : Type) [Field K] (n : ℕ) : Tensors K (Fin n) n →ₗ[K] Regular K n :=
  Finsupp.linearCombination K (pick K)

theorem labels_word (K : Type) [Field K] (w : Fin n → Fin n) :
    labels K n (basisWord K w) = pick K w := by
  rw [labels,basisWord,Finsupp.linearCombination_single,one_smul]

theorem pick_perm (K : Type) [Field K] (w : Fin n → Fin n) (g : Perms n) :
    pick K (w ∘ g) = pick K w * of K _ g := by
  by_cases hw : Function.Bijective w
  · rw [pick,pick,dite_eq_left hw,dite_eq_left (hw.comp g.bijective), ← map_mul]
    exact congrArg (of K _) (Equiv.ext (fun _ => rfl))
  · have hne : ¬Function.Bijective (w ∘ g) := by
      intro h
      exact hw (by simpa [Function.comp_assoc] using h.comp g.symm.bijective)
    rw [pick,pick,dite_eq_right hne,dite_eq_right hw,zero_mul]

theorem labels_substitute (w : Fin n → Fin n) (a : Regular K n) :
    labels K n (substitute w a) = pick K w * a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [sub_perm,labels_word,pick_perm]
  | add x y hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | smul r x hx => rw [map_smul,map_smul,hx,Algebra.mul_smul_comm]

theorem labels_place (a : Regular K n) :
    (labels K n).comp (place (Fin n) a) = (LinearMap.mulRight K a).comp (labels K n) := by
  apply tensor_ext
  intro w
  rw [LinearMap.comp_apply,on_word,labels_substitute,LinearMap.comp_apply,labels_word]
  rfl

theorem recover_label (a : Regular K n) : labels K n (substitute id a) = a := by
  have hp : pick K (id : Fin n → Fin n) = 1 := by
    rw [pick,dite_eq_left Function.bijective_id]
    exact (congrArg (of K _) (show Equiv.ofBijective id (Function.bijective_id (α := Fin n)) =
      (1 : Perms n) from Equiv.ext fun _ => rfl)).trans (map_one _)
  rw [labels_substitute,hp,one_mul]

theorem membership {a b : Regular K n} :
    b ∈ principal a ↔ put (id : Fin n → Fin n) b ∈ space (Fin n) a := by
  constructor
  · intro h
    exact space_le h (word_in_space _ _)
  · rintro ⟨x,hx⟩
    have he : place (Fin n) a x = substitute id b := pack_injective hx
    have ht := LinearMap.congr_fun (labels_place a) x
    rw [LinearMap.comp_apply,he,recover_label,LinearMap.comp_apply] at ht
    exact Submodule.mem_span_singleton.mpr ⟨labels K n x,ht.symm⟩

end Place

end LieProportions

end
end CommutingLifts
