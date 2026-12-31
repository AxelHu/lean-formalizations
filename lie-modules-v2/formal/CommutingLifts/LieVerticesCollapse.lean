module
public import CommutingLifts.LieVerticesShortInterval

/-!
# A coatom of the partition lattice and its complementary pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {X Y : Type}

namespace Partition

def pull (f : X → Y) (hf : Function.Surjective f) : Setoid Y ↪o Setoid X where
  toFun := Setoid.comap f
  inj' := by
    intro s t eq
    apply Setoid.ext
    intro i j
    obtain ⟨a,rfl⟩ := hf i
    obtain ⟨b,rfl⟩ := hf j
    exact Setoid.ext_iff.mp eq a b
  map_rel_iff' := by
    intro s t
    constructor
    · intro h i j
      obtain ⟨a,rfl⟩ := hf i
      obtain ⟨b,rfl⟩ := hf j
      exact fun hi => h (x := a) (y := b) hi
    · exact fun h _ _ hs => h hs

theorem image (f : X → Y) (hf : Function.Surjective f)
    (r : Setoid X) (hle : Setoid.ker f ≤ r) :
    ∃ s, pull f hf s = r := by
  let g := Function.surjInv hf
  have back : ∀ x, r (g (f x)) x :=
    fun x => hle (Setoid.ker_def.mpr (Function.surjInv_eq hf (f x)))
  refine ⟨r.comap g,Setoid.ext fun x y => ?_⟩
  change r (g (f x)) (g (f y)) ↔ r x y
  exact ⟨fun h => r.trans (r.symm (back x)) (r.trans h (back y)),
    fun h => r.trans (back x) (r.trans h (r.symm (back y)))⟩

abbrev Tail (b : X) := {x : X // x ≠ b}

abbrev cut (a : X) := Setoid.ker (fun x => x = a)

def contract {a b : X} (h : b ≠ a) (i : X) : Tail b :=
  if he : i = b then ⟨a,Ne.symm h⟩ else ⟨i,he⟩

variable {a b : X} (h : b ≠ a)

theorem onto : Function.Surjective (contract h) :=
  fun x => ⟨x.val,by simp [contract,x.property]⟩

theorem identified : contract h a = contract h b := by
  simp [contract,h.symm]

theorem apart {i j : X} (eq : contract h i = contract h j) :
    i = j ∨ (i = b ∧ j = a) ∨ (i = a ∧ j = b) := by
  by_cases hi : i = b <;> by_cases hj : j = b <;>
    simp [contract,hi,hj] at eq ⊢
  · exact Or.inr eq.symm
  · exact eq
  · exact eq

theorem factor {s : Setoid X} (hb : s a b) : Setoid.ker (contract h) ≤ s := by
  intro i j hij
  rcases apart h hij with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.refl _
  · exact s.symm hb
  · exact hb

theorem pair_short : Short ⊥ (Setoid.ker (contract h)) := by
  intro s _ hs
  by_cases hb : s a b
  · exact Or.inr (le_antisymm hs (factor h hb))
  left
  apply le_antisymm _ bot_le
  intro i j hij
  rcases apart h (hs hij) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact False.elim (hb (s.symm hij))
  · exact False.elim (hb hij)

theorem strict : (⊥ : Setoid X) ≠ Setoid.ker (contract h) := by
  intro eq
  have hab : (⊥ : Setoid X) a b := eq.symm ▸
    (show Setoid.ker (contract h) a b from identified h)
  exact h (Eq.symm hab)

theorem rooted {s : Setoid (Tail b)} (hs : Spine (contract h a) s) :
    Spine a (pull (contract h) (onto h) s) := by
  intro i j hij
  rcases hs _ _ hij with he|he
  · exact Or.inl he
  rcases apart h he with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr rfl
  · exact Or.inl (s.symm hij)
  · exact Or.inl (s.refl _)

end Partition
end Flags

end LieVertices

end
end CommutingLifts
