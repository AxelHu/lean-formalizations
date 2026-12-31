module

public import CommutingLifts.LieVerticesYoungFreeDegree

/-!
# Lifting the derived alphabet in the abstract free Lie algebra
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A}

def adFree (R : Type) [CommRing R] (x a : A) : ℕ → FreeLieAlgebra R A
  | 0 => FreeLieAlgebra.of R a
  | i+1 => ⁅FreeLieAlgebra.of R x,adFree R x a i⁆

def liftRest (x : A) : FreeLieAlgebra R (Rest x) →ₗ⁅R⁆ FreeLieAlgebra R A :=
  FreeLieAlgebra.lift R (fun b => adFree R x b.1.val b.2)

theorem liftRest_letter (b : Rest x) :
    liftRest x (FreeLieAlgebra.of R b) = adFree R x b.1.val b.2 :=
  FreeLieAlgebra.lift_of_apply _ _

theorem liftRest_up (b : Rest x) :
    liftRest x (FreeLieAlgebra.of R (up b)) =
      ⁅FreeLieAlgebra.of R x,liftRest x (FreeLieAlgebra.of R b)⁆ := by
  rw [liftRest_letter,liftRest_letter,up,adFree]

theorem readFree_liftRest (x : A) (v : FreeLieAlgebra R (Rest x)) :
    readFree R A (liftRest x v) = expand x (readFree R _ v) := by
  have he : (readFree R A).comp (liftRest x) =
      (expand x).toLieHom.comp (readFree R (Rest x)) := by
    apply FreeLieAlgebra.hom_ext
    intro b
    rw [LieHom.comp_apply,LieHom.comp_apply,liftRest_letter,readFree_letter,
      AlgHom.toLieHom_apply,expand_X]
    induction b.2 with
    | zero => exact readFree_letter _
    | succ i ih => rw [adFree,readFree_lie,readFree_letter,ih,adWord]
  exact DFunLike.congr_fun he v

theorem liftRest_letter_mem (w : A → Multiset D) (b : Rest x) :
    Generated R w (newWeight w x b) (liftRest x (FreeLieAlgebra.of R b)) := by
  obtain ⟨a,i⟩ := b
  induction i with
  | zero => rw [newWeight_zero,liftRest_letter,adFree]; exact .letter _
  | succ i ih =>
    change Generated R w (newWeight w x (up (a,i)))
      (liftRest x (FreeLieAlgebra.of R (up (a,i))))
    rw [newWeight_up,liftRest_up]
    exact .lie (.letter _) ih

theorem liftRest_mem {v : FreeLieAlgebra R (Rest x)} (hv : Generated R (newWeight w x) α v) :
    Generated R w α (liftRest x v) := by
  induction hv with
  | letter => exact liftRest_letter_mem _ _
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ha hb => rw [map_add]; exact .add ha hb
  | scale _ _ h => rw [map_smul]; exact .scale _ h
  | lie _ _ ha hb => rw [LieHom.map_lie]; exact .lie ha hb

theorem liftRest_ad {v : FreeLieAlgebra R (Rest x)} (hv : Generated R (newWeight w x) α v) :
    ∃ z, Generated R (newWeight w x) (w x + α) z ∧
      ⁅FreeLieAlgebra.of R x,liftRest x v⁆ = liftRest x z := by
  induction hv with
  | letter b =>
    rw [← newWeight_up]
    exact ⟨_,.letter (up b),(liftRest_up b).symm⟩
  | zero => exact ⟨0,.zero _,by rw [map_zero,lie_zero]⟩
  | add _ _ ha hb =>
    obtain ⟨u,hu,hu'⟩ := ha
    obtain ⟨v,hv,hv'⟩ := hb
    exact ⟨_,.add hu hv,by rw [map_add,lie_add,hu',hv',map_add]⟩
  | scale r _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨_,.scale r hu,by rw [map_smul,lie_smul,he,map_smul]⟩
  | @lie α β u v hu hv ih₁ ih₂ =>
    obtain ⟨a,ha,ha'⟩ := ih₁
    obtain ⟨b,hb,hb'⟩ := ih₂
    refine ⟨⁅a,v⁆ + ⁅u,b⁆,.add ?_ ?_,?_⟩
    · rw [← add_assoc]; exact .lie ha hv
    · rw [add_left_comm]; exact .lie hu hb
    rw [LieHom.map_lie,leibniz_lie,ha',hb',map_add,LieHom.map_lie,LieHom.map_lie]

end
end CommutingLifts.LieVertices.Young
