module
public import CommutingLifts.LieVerticesWordSplit

/-!
# Permutation support and unique cuts in products of words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [CommRing K]


open Submodule

def rearrangements (K : Type) [CommRing K] (s : List A) : Submodule K (W K A) :=
  span K (letterWord K '' {x | x.Perm s})

theorem mono_mem (s : List A) : letterWord K s ∈ rearrangements K s :=
  subset_span ⟨s,List.Perm.refl _,rfl⟩

theorem order_mem {s t : List A} {u : W K A} (hu : u ∈ rearrangements K s) (hs : s.Perm t) :
    u ∈ rearrangements K t := by
  refine (span_le.mpr ?_ : rearrangements K s ≤ rearrangements K t) hu
  rintro _ ⟨x,hx,rfl⟩
  exact subset_span ⟨x,List.Perm.trans hx hs,rfl⟩

theorem mul_mem_words {x y : List A} {u v : W K A} (hu : u ∈ rearrangements K x)
    (hv : v ∈ rearrangements K y) : u*v ∈ rearrangements K (x ++ y) := by
  induction hu,hv using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    rw [concat]
    exact subset_span ⟨a ++ b,List.Perm.append ha hb,rfl⟩
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left _ _ _ _ _ h₁ => rw [Algebra.smul_mul_assoc]; exact smul_mem _ _ h₁
  | smul_right _ _ _ _ _ h₁ => rw [Algebra.mul_smul_comm]; exact smul_mem _ _ h₁

theorem bracket_mem {x y : List A} {u v : W K A} (hu : u ∈ rearrangements K x)
    (hv : v ∈ rearrangements K y) : bracket u v ∈ rearrangements K (x ++ y) :=
  sub_mem (mul_mem_words hu hv) (order_mem (mul_mem_words hv hu) List.perm_append_comm)

theorem comb_mem (x : List A) : comb K x ∈ rearrangements K x := by
  induction x using List.reverseRecOn with
  | nil => exact zero_mem _
  | append_singleton x a ih =>
    by_cases h : x = []
    · subst x; exact mono_mem [a]
    rw [comb_concat h]
    exact bracket_mem ih (mono_mem _)

theorem perm_of_at {s v : List A} {u : W K A} (hu : u ∈ rearrangements K s)
    (h : atWord v u ≠ 0) : v.Perm s := by
  by_contra hv
  apply h
  clear h
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    rw [at_word, ite_eq_right (show x ≠ v by rintro rfl; exact hv hx)]
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, zero_add]
  | smul _ _ _ ha => rw [map_smul, ha, smul_zero]

theorem cut {s t : List A} {u v : W K A} (hu : u ∈ rearrangements K s)
    (hv : v ∈ rearrangements K t) (w z : List A) (hw : w.length = s.length) :
    atWord (w ++ z) (u*v) = atWord w u * atWord z v := by
  induction hu,hv using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    rw [concat, at_word, at_word, at_word]
    have h : a ++ b = w ++ z ↔ a = w ∧ b = z :=
      ⟨fun e => List.append_inj e ((List.Perm.length_eq ha).trans hw.symm),
        by rintro ⟨rfl,rfl⟩; rfl⟩
    by_cases a' : a = w <;> by_cases b' : b = z <;> simp [h, a', b']
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | smul_left _ _ _ _ _ h₁ => rw [Algebra.smul_mul_assoc, map_smul, h₁, map_smul, smul_mul_assoc]
  | smul_right _ _ _ _ _ h₁ =>
    rw [Algebra.mul_smul_comm, map_smul, h₁, map_smul, mul_smul_comm]

theorem product_support {s t w : List A} {u v : W K A} (hu : u ∈ rearrangements K s)
    (hv : v ∈ rearrangements K t) (h : atWord w (u*v) ≠ 0) :
    ∃ x y : List A, w = x ++ y ∧ x.Perm s ∧ y.Perm t ∧
      atWord w (u*v) = atWord x u * atWord y v := by
  have len := (perm_of_at (mul_mem_words hu hv) h).length_eq
  rw [List.length_append] at len
  have he : (w.take s.length).length = s.length := by simp [len]
  have e := cut hu hv _ (w.drop s.length) he
  rw [List.take_append_drop] at e
  rw [e] at h
  exact ⟨_,_,(List.take_append_drop _ _).symm,
    perm_of_at hu (left_ne_zero_of_mul h),perm_of_at hv (right_ne_zero_of_mul h),e⟩

end Word

end LieVertices

end
end CommutingLifts
