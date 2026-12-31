module
public import CommutingLifts.LieVerticesCollapse

/-!
# The unique first partner of a letter in a critical partition flag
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

variable {a : X}

abbrev Partners (a : X) := Complement ⊥ (cut a) ⊤

def link (a : X) (b : Tail a) : Partners a := by
  let s := Setoid.ker (contract b.property)
  refine ⟨s,?_,?_⟩
  · let t := s ⊔ cut a
    have h : t a b.val := (show s ≤ t from le_sup_left)
      (show s a b.val from identified b.property)
    have h₁ (x : X) : t a x := by
      by_cases hx : x = a
      · exact hx.symm ▸ t.refl x
      exact t.trans h ((show cut a ≤ t from le_sup_right)
        (Setoid.ker_def.mpr (propext (iff_of_false b.property hx))))
    exact Setoid.eq_top_iff.mpr fun i j => t.trans (t.symm (h₁ i)) (h₁ j)
  · apply le_antisymm _ bot_le
    rintro i j ⟨hij,he⟩
    have e : i = a ↔ j = a := iff_of_eq (Setoid.ker_def.mp he)
    rcases apart b.property hij with h|⟨h,k⟩|⟨h,k⟩
    · exact h
    · exact False.elim (b.property (h.symm.trans (e.mpr k)))
    · exact False.elim (b.property (k.symm.trans (e.mp h)))

theorem choose_partner [Nontrivial X] (s : Partners a) :
    ∃ b : Tail a, s.val a b.val := by
  by_contra h
  have bound : s.val ≤ cut a := by
    intro x y he
    apply Setoid.ker_def.mpr
    apply propext
    constructor
    · intro hx
      subst x
      by_contra hy
      exact h ⟨⟨y,hy⟩,he⟩
    · intro hy
      subst y
      by_contra hx
      exact h ⟨⟨x,hx⟩,s.val.symm he⟩
  have eq : cut a = ⊤ := (sup_eq_right.mpr bound).symm.trans s.property.1
  obtain ⟨b,hb⟩ := exists_ne a
  exact hb (iff_of_eq (Setoid.ker_def.mp (Setoid.eq_top_iff.mp eq b a)) |>.mpr rfl)

theorem identifies (s : Partners a) {b c : Tail a} (hb : s.val a b.val)
    (hc : s.val a c.val) : b = c := by
  apply Subtype.ext
  have h : (s.val ⊓ cut a) b.val c.val :=
    ⟨s.val.trans (s.val.symm hb) hc,Setoid.ker_def.mpr
      (propext (iff_of_false b.property c.property))⟩
  rw [s.property.2] at h
  exact h

theorem determined (s : Partners a) {b : Tail a} (hb : s.val a b.val) :
    s = link a b := by
  apply Subtype.ext
  apply le_antisymm _ (factor b.property hb)
  intro x y he
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      exact (link a b).val.refl _
    let c : Tail a := ⟨y,hy⟩
    have hh : b.val = y := congrArg Subtype.val (identifies (c := c) s hb he)
    rw [← hh]
    exact identified b.property
  by_cases hy : y = a
  · subst y
    let c : Tail a := ⟨x,hx⟩
    have hh : b.val = x := congrArg Subtype.val (identifies (c := c) s hb (s.val.symm he))
    rw [← hh]
    exact (identified b.property).symm
  have e : (s.val ⊓ cut a) x y :=
    ⟨he,Setoid.ker_def.mpr (propext (iff_of_false hx hy))⟩
  rw [s.property.2] at e
  change x = y at e
  subst x
  exact (link a b).val.refl _

theorem antichain [Nontrivial X] (s t : Partners a) (h : s.val ≤ t.val) : s = t := by
  obtain ⟨b,hb⟩ := choose_partner s
  exact (determined s hb).trans (determined t (h hb)).symm

def partners [Nontrivial X] (a : X) : Tail a ≃ Partners a :=
  Equiv.ofBijective (link a) (by
    constructor
    · intro b c h
      have hb : (link a b).val a b.val := identified b.property
      rw [h] at hb
      exact identifies (link a c) hb (identified c.property)
    · intro s
      obtain ⟨b,hb⟩ := choose_partner s
      exact ⟨b,(determined s hb).symm⟩)

end Partition
end Flags

end LieVertices

end
end CommutingLifts
