module

public import CommutingLifts.LieVerticesYoungFreeEliminate
public import CommutingLifts.LieVerticesYoungInduction

/-!
# Faithfulness of the associative realization, in every homogeneous degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

theorem free_empty (hw : ∀ a, N < (w a).card) {u : FreeLieAlgebra R A}
    (hu : Generated R w α u) (hα : α.card ≤ N) : u = 0 := by
  induction hu with
  | letter a => exact (not_le_of_gt (hw a) hα).elim
  | zero => rfl
  | add _ _ ha hb => rw [ha hα,hb hα,add_zero]
  | scale _ _ h => rw [h hα,smul_zero]
  | lie _ _ ha _ =>
    rw [Multiset.card_add] at hα
    rw [ha (by omega),zero_lie]

theorem compress_X (x : A) : compress x (X R x) = 0 := by
  have h := compress_pivot (x := x) (1 : W R A)
  rwa [compress_one,raise_one,mul_one] at h

theorem readFree_separate {r : R} {v : FreeLieAlgebra R (Rest x)}
    (h : readFree R A (r • FreeLieAlgebra.of R x + liftRest x v) = 0) :
    r = 0 ∧ readFree R (Rest x) v = 0 := by
  rw [map_add,map_smul,readFree_letter,readFree_liftRest] at h
  have hv := congrArg (compress x) h
  rw [map_add,map_smul,compress_X,smul_zero,zero_add,compress_expand,map_zero] at hv
  rw [hv,map_zero,add_zero] at h
  have hr := congrArg (atWord [x]) h
  rw [map_smul,X,at_word,ite_eq_left rfl,smul_eq_mul,mul_one,map_zero] at hr
  exact ⟨hr,hv⟩

theorem readFree_zero (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) {u : FreeLieAlgebra R A} (hu : Generated R w α u)
    (he : readFree R A u = 0) : u = 0 := by
  revert u
  refine elimination N (fun {T} f => ∀ {v : FreeLieAlgebra R T},
      Generated R f α v → readFree R T v = 0 → v = 0) ?_ ?_ w hw hf
  · intro T f _ _ ht v hv _
    exact free_empty ht hv hα
  intro T f _ _ y _ ih v hv he
  obtain ⟨r,_,z,hz,rfl⟩ := free_split y hv
  obtain ⟨hr,he'⟩ := readFree_separate he
  rw [hr,zero_smul,ih hz he',map_zero,add_zero]

theorem readFree_inj (R : Type) [CommRing R] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) :
    Function.Injective ((readFree R A).toLinearMap.domRestrict (freePiece R w α)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  exact Subtype.ext (readFree_zero hw hf hα u.property hu)

def freeEquiv (R : Type) [CommRing R] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) : freePiece R w α ≃ₗ[R] ordinary R w α :=
  (LinearEquiv.ofInjective _ (readFree_inj R hw hf hα)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.domRestrict,LinearMap.range_comp,Submodule.range_subtype,readFree_image]))

theorem freeEquiv_val (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) (u : freePiece R w α) :
    (freeEquiv R hw hf hα u).val = readFree R A u.val := rfl

end
end CommutingLifts.LieVertices.Young
