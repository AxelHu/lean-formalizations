module

public import CommutingLifts.LieVerticesYoungFreeLift

/-!
# Separating the pivot from all abstract Lie brackets
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A}

theorem Generated.neg {u : FreeLieAlgebra R A} (h : Generated R w α u) :
    Generated R w α (-u) := by
  simpa only [neg_one_smul] using h.scale (-1)

theorem scaled_ad {r : R} (hr : r ≠ 0 → w x = α)
    {v : FreeLieAlgebra R (Rest x)} (hv : Generated R (newWeight w x) β v) :
    ∃ z, Generated R (newWeight w x) (α+β) z ∧
      ⁅r • FreeLieAlgebra.of R x,liftRest x v⁆ = liftRest x z := by
  by_cases he : r = 0
  · exact ⟨0,.zero _,by rw [he,zero_smul,zero_lie,map_zero]⟩
  obtain ⟨u,hu,hu'⟩ := liftRest_ad hv
  rw [← hr he]
  exact ⟨_,.scale r hu,by rw [smul_lie,hu',map_smul]⟩

theorem liftRest_bracket {r s : R} (hr : r ≠ 0 → w x = α) (hs : s ≠ 0 → w x = β)
    {u v : FreeLieAlgebra R (Rest x)} (hu : Generated R (newWeight w x) α u)
    (hv : Generated R (newWeight w x) β v) :
    ∃ z, Generated R (newWeight w x) (α+β) z ∧
      ⁅r • FreeLieAlgebra.of R x + liftRest x u,s • FreeLieAlgebra.of R x + liftRest x v⁆ =
        liftRest x z := by
  obtain ⟨a,ha,ha'⟩ := scaled_ad hr hv
  obtain ⟨b,hb,hb'⟩ := scaled_ad hs hu
  rw [add_comm β] at hb
  refine ⟨_,.add ha (.add hb.neg (.lie hu hv)),?_⟩
  rw [add_lie,lie_add,lie_add,ha',← lie_skew (liftRest x u) (s • FreeLieAlgebra.of R x),
    hb',smul_lie,lie_smul,lie_self,smul_zero,smul_zero,zero_add,map_add,
    map_add,map_neg,LieHom.map_lie]

/-- A formal homogeneous Lie polynomial has a normal form over every
commutative base ring. The pivot can only occur in its own weight. -/
theorem free_split (x : A) {u : FreeLieAlgebra R A} (hu : Generated R w α u) :
    ∃ r : R, (r ≠ 0 → w x = α) ∧
      ∃ v, Generated R (newWeight w x) α v ∧ u = r • FreeLieAlgebra.of R x + liftRest x v := by
  induction hu with
  | letter a =>
    by_cases h : a = x
    · subst a
      exact ⟨1,fun _ => rfl,0,.zero _,by rw [one_smul,map_zero,add_zero]⟩
    let b : Rest x := (⟨a,h⟩,0)
    refine ⟨0,fun he => (he rfl).elim,FreeLieAlgebra.of R b,?_,?_⟩
    · rw [show w a = newWeight w x b from (newWeight_zero w b.1).symm]
      exact .letter _
    rw [zero_smul,zero_add,liftRest_letter]
    rfl
  | zero =>
    exact ⟨0,fun he => (he rfl).elim,0,.zero _,by rw [zero_smul,map_zero,add_zero]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨r,hr,u,hu,rfl⟩ := ih₁
    obtain ⟨s,hs,v,hv,rfl⟩ := ih₂
    refine ⟨r+s,?_,_,.add hu hv,?_⟩
    · intro he
      by_cases h : r = 0
      · rw [h,zero_add] at he
        exact hs he
      exact hr h
    rw [add_smul,map_add]
    abel
  | scale t _ ih =>
    obtain ⟨r,hr,u,hu,rfl⟩ := ih
    exact ⟨t*r,fun h => hr (right_ne_zero_of_mul h),_,.scale t hu,
      by rw [smul_add,mul_smul,map_smul]⟩
  | lie _ _ ih₁ ih₂ =>
    obtain ⟨r,hr,u,hu,rfl⟩ := ih₁
    obtain ⟨s,hs,v,hv,rfl⟩ := ih₂
    obtain ⟨z,hz,he⟩ := liftRest_bracket hr hs hu hv
    exact ⟨0,fun h => (h rfl).elim,z,hz,by rw [zero_smul,zero_add,he]⟩

end
end CommutingLifts.LieVertices.Young
