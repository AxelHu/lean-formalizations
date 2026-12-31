module
public import CommutingLifts.LieVerticesWordReverse

/-!
# A normalizer-natural coefficient on a word followed by its reflected translate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [Field K] {n m : ℕ}


variable {z : Sn n}

def mirror (z : Sn n) (w : List (Letter n)) := w ++ (w.map z).reverse

def diagonal (z : Sn n) : W K (Letter n) →ₗ[K] (List (Letter n) → K) :=
  LinearMap.pi fun w => atWord (mirror z w)

def value : W K A →ₗ[K] (List A → K) := LinearMap.pi atWord

theorem value_faithful : Function.Injective (value (K := K) (A := A)) := by
  intro u v he
  apply (coeffLinearEquiv K).injective
  ext x
  exact congrFun he x.toList

theorem map_twice (hz : z*z = 1) (x : List (Letter n)) : (x.map z).map z = x := by
  rw [List.map_map]
  change x.map ⇑(z * z) = x
  rw [hz];exact List.map_id _

theorem commute_word (z g : Sn n) (h : g*z = z*g) (w : List (Letter n)) :
    mirror z (w.map g) = (mirror z w).map g := by
  rw [mirror,mirror,List.map_append,List.map_reverse,List.map_map,List.map_map]
  change _ ++ (w.map ⇑(z*g)).reverse = _ ++ (w.map ⇑(g*z)).reverse
  rw [h]

theorem commute_diag (z g : Sn n) (h : g*z = z*g) (u : W K (Letter n))
    (v : W K (Letter n)) (hu : diagonal z u = value v) :
    diagonal z (subst g u) = value (subst g v) := by
  funext w
  obtain ⟨x,rfl⟩ : ∃ x, w = List.map g x := by
    exact ⟨w.map g.symm,by simp [List.map_map,Function.comp_def]⟩
  change atWord (mirror z (x.map g)) (subst g u) = atWord (x.map g) (subst g v)
  rw [commute_word z g h,sub_at g.injective,sub_at g.injective]
  exact congrFun hu x

variable [CharP K 2]

theorem kills (hn : 1 ≤ n) (hz : z*z = 1) (v : lie K n) :
    diagonal z (readLie K n (Actual.Involution.delta K _ z v)) = 0 := by
  change diagonal z (readLie K n (v + Actual.act K _ _ z v)) = _
  rw [map_add,read_action]
  funext w
  change atWord (mirror z w) (_ + _) = 0
  have e : (mirror z w).reverse.map z = mirror z w := by
    rw [mirror,List.reverse_append,List.reverse_reverse,List.map_append,map_twice hz,List.map_reverse]
  have he : atWord (mirror z w) (subst z (readLie K n v)) =
      atWord (mirror z w) (readLie K n v) := by
    refine (congrArg (fun x => atWord x (subst z (readLie K n v))) e.symm).trans ?_
    rw [sub_at z.injective]
    simpa only [reverse_lie hn] using reverse_at (mirror z w) (readLie K n v)
  rw [map_add,he,CharTwo.add_self_eq_zero]

def paired (K : Type) [Field K] (z : Sn n) (v : List (Letter n)) :=
  bracket (comb K v) (comb K (v.map z))

theorem diagonal_half (v w : List (Letter n)) :
    atWord (mirror z w) (comb K v * comb K (v.map z)) = atWord w (comb K v) := by
  by_cases h : w.length = v.length
  · rw [mirror,cut (comb_mem _) (comb_mem _) _ _ h,← subst_comb]
    have e := reverse_at (w.map z) (comb K (v.map z))
    rw [reverse_comb,← subst_comb,sub_at z.injective] at e
    rw [e,binary]
  · have hl : atWord w (comb K v) = 0 :=
      by_contra fun e => h (perm_of_at (comb_mem _) e).length_eq
    rw [hl]
    by_contra hc
    have he := (perm_of_at (mul_mem_words (comb_mem _) (comb_mem _)) hc).length_eq
    simp only [mirror,List.length_append,List.length_reverse,List.length_map] at he
    omega

theorem diagonal_pair (hz : z*z = 1) (v : List (Letter n)) :
    diagonal z (paired K z v) = value (comb K v + comb K (v.map z)) := by
  funext w
  change atWord (mirror z w) (bracket (comb K v) (comb K (v.map z))) = atWord w (comb K v + comb K (v.map z))
  have e := diagonal_half (K := K) (z := z) (v.map z) w
  rw [map_twice hz] at e
  rw [bracket,map_sub,diagonal_half,e,sub_eq_add_neg,CharTwo.neg_eq,map_add]

end Word

end LieVertices

end
end CommutingLifts
