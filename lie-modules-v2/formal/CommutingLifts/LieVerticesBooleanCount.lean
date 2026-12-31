module
public import CommutingLifts.LieVerticesAffineDimension

/-!
# One critical Boolean flag and the top class, including the empty set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Boolean

variable {X : Type} {A : Set X} {x : X}

def deleted (hx : x ∈ A) : Complement ⊥ ({x} : Set X) A :=
  ⟨A \ {x},by
    constructor
    · change (A \ {x}) ∪ {x} = A
      ext y
      by_cases he : y = x
      · subst y; simp [hx]
      · simp [he]
    · change (A \ {x}) ∩ {x} = ∅
      ext y
      simp⟩

theorem unique (hx : x ∈ A) (a : Complement ⊥ ({x} : Set X) A) :
    a = deleted hx := by
  apply Subtype.ext
  change a.val = A \ {x}
  have h : a.val ∪ {x} = A := a.property.1
  have v : a.val ∩ {x} = ∅ := a.property.2
  ext y
  have he : y ∈ A ↔ y ∈ a.val ∨ y ∈ ({x} : Set X) := iff_of_eq (congrArg
    (fun s : Set X => y ∈ s) h.symm)
  rw [Set.mem_sdiff,he]
  exact ⟨fun hy => ⟨Or.inl hy,fun h' => Set.notMem_empty y
    (v ▸ show y ∈ a.val ∩ {x} from ⟨hy,h'⟩)⟩,fun hy => hy.1.resolve_right hy.2⟩

variable [Fintype X]

theorem strict : StrictMono (Set.ncard : Set X → ℕ) :=
  fun _ _ h => Set.ncard_lt_ncard h

theorem lower (hx : x ∈ A) (a : Complement ⊥ ({x} : Set X) A) :
    a.val.ncard + 1 = A.ncard := by
  rw [unique hx a]
  change (A \ {x}).ncard + 1 = A.ncard
  rw [← Set.ncard_insert_of_notMem (show x ∉ A \ {x} by simp),
    show insert x (A \ {x}) = A by
      ext y; by_cases he : y = x
      · subst y; simp [hx]
      · simp [he]]

open scoped Flags.Complement

theorem counted (n : ℕ) (eq : A.ncard = n) :
    ∃ d : Rule ⊥ A, d.Single (n : ℤ) ∧ Fintype.card d.cells = 1 := by
  induction n generalizing A with
  | zero =>
    have e : A = ⊥ := Set.not_nonempty_iff_eq_empty.mp fun h =>
      ((Set.ncard_pos (Set.toFinite A)).mpr h).ne' eq
    subst A
    rw [Nat.cast_zero]
    exact ⟨_,Short.zero _,(Short.singleton _).count le_rfl⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite A)).mp (show 0 < A.ncard by omega)
    have le : ({x} : Set X) ≤ A := Set.singleton_subset_iff.mpr hx
    let anti := Ranked.anti Set.ncard strict (lower hx)
    let B := fun y => (Ranked.short Set.ncard strict (lower hx y)).rule
    have ht (y : Complement ⊥ ({x} : Set X) A) : y.val.ncard = n :=
      Nat.succ.inj ((lower hx y).trans eq)
    choose U hu hc using fun y => ih (ht y)
    refine ⟨Complement.glue bot_le le anti U B,?_,?_⟩
    · apply Complement.concentration bot_le le anti U B (fun _ => (n : ℤ)) hu
      intro y
      rw [show ((n.succ : ℤ) - n) = 1 by omega]
      exact (Ranked.short Set.ncard strict (lower hx y)).one
        (fun e => by have hy := lower hx y; rw [e] at hy; omega)
    · rw [Complement.count bot_le le anti U B hc
        (fun y => (Ranked.short Set.ncard strict (lower hx y)).count
          (le_sup_left.trans_eq y.property.1)),mul_one,mul_one]
      exact Fintype.card_eq_one_iff.mpr ⟨deleted hx,unique hx⟩

theorem line (K : Type) [Field K] :
    finrank K (Homology (lin (Symmetry.mat (Set X) K))) = 1 := by
  obtain ⟨r,h,c⟩ := counted (A := (⊤ : Set X)) _ (Set.ncard_univ X)
  exact (r.coordinates K h).finrank_eq.trans ((finrank_pi _).trans c)

end Flags.Boolean

end LieVertices

end
end CommutingLifts
