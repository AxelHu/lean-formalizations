module

public import CommutingLifts.LieVerticesYoungFreeEmbedding

/-!
# One eliminated pivot provides either one rank or none
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

def insertBlock (R : Type) [CommRing R] (w : A → Multiset D) (x : A) (α : Multiset D) :
    freePiece R (newWeight w x) α →ₗ[R] freePiece R w α :=
  ((liftRest x).toLinearMap.domRestrict _).codRestrict _ (fun u => liftRest_mem u.property)

def insertBoth (R : Type) [CommRing R] (h : w x = α) :
    R × freePiece R (newWeight w x) α →ₗ[R] freePiece R w α where
  toFun q := ⟨q.1 • FreeLieAlgebra.of R x + liftRest x q.2.val,
    Generated.add (.scale q.1 (h ▸ Generated.letter x)) (liftRest_mem q.2.property)⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul,map_add]
    abel
  map_smul' r a := by
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
      RingHom.id_apply,smul_eq_mul,mul_smul,map_smul,smul_add]

theorem separate_blocks (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) {r : R} {u : freePiece R (newWeight w x) α}
    (he : r • FreeLieAlgebra.of R x + liftRest x u.val = 0) : r = 0 ∧ u = 0 := by
  obtain ⟨hr,hu⟩ := readFree_separate (R := R) (x := x) (r := r) (v := u.val)
    (by rw [he,map_zero])
  exact ⟨hr,Subtype.ext (readFree_zero (hw.rest x) (bounded_rest x hf) hα u.property hu)⟩

def freeSkip (R : Type) [CommRing R] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) (hx : w x ≠ α) :
    freePiece R (newWeight w x) α ≃ₗ[R] freePiece R w α := by
  apply LinearEquiv.ofBijective (insertBlock R w x α)
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have he : liftRest x v.val = 0 := congrArg Subtype.val hv
    exact (separate_blocks hw hf hα (r := 0) (u := v) (by rw [he,zero_smul,add_zero])).2
  intro u
  obtain ⟨r,hr,v,hv,he⟩ := free_split x ((free_mem _).mp u.property)
  have hz : r = 0 := Classical.byContradiction fun h => hx (hr h)
  rw [hz,zero_smul,zero_add] at he
  exact ⟨⟨v,hv⟩,Subtype.ext he.symm⟩

def freeTake (R : Type) [CommRing R] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) (hx : w x = α) :
    (R × freePiece R (newWeight w x) α) ≃ₗ[R] freePiece R w α := by
  apply LinearEquiv.ofBijective (insertBoth R hx)
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨r,v⟩ hv
    have he : r • FreeLieAlgebra.of R x + liftRest x v.val = 0 := congrArg Subtype.val hv
    obtain ⟨hr,hv⟩ := separate_blocks hw hf hα he
    exact Prod.ext hr hv
  intro u
  obtain ⟨r,_,v,hv,he⟩ := free_split x ((free_mem _).mp u.property)
  exact ⟨(r,⟨v,hv⟩),Subtype.ext he.symm⟩

end
end CommutingLifts.LieVertices.Young
