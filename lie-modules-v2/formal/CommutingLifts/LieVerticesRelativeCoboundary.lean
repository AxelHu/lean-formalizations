module
public import CommutingLifts.LieVerticesRelativeCompletions

/-!
# The zero-extended flag vector is a cycle for the author's transposed matrix
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

theorem partial_sum {I J A : Type} [Fintype I] [Fintype J] [AddCommGroup A]
    {f : I → A} {g : J → A} (r : I → J → Prop)
    (left : ∀ ⦃i⦄, f i ≠ 0 → ∃ j, r i j) (right : ∀ ⦃j⦄, g j ≠ 0 → ∃ i, r i j)
    (one : ∀ ⦃i j j'⦄, r i j → r i j' → j = j')
    (other : ∀ ⦃i i' j⦄, r i j → r i' j → i = i')
    (value : ∀ ⦃i j⦄, r i j → f i = g j) : ∑ i, f i = ∑ j, g j := by
  have single {X : Type} [Fintype X] (s : X → Prop) (w : A)
      (h : w ≠ 0 → ∃ x, s x) (hs : ∀ ⦃x y⦄, s x → s y → x = y) :
      (∑ x, if s x then w else 0) = w := by
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨x,hx⟩ := h hw
    rw [sum_eq_single x,ite_eq_left hx]
    · exact fun y _ hy => ite_eq_right (fun h' => hy (hs h' hx))
    · simp
  calc
    ∑ i, f i = ∑ i, ∑ j, if r i j then f i else 0 :=
      sum_congr rfl fun _ _ => (single _ _ (fun h => left h) (fun _ _ h h' => one h h')).symm
    _ = ∑ i, ∑ j, if r i j then g j else 0 := by
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      split
      next h => exact value h
      next => rfl
    _ = ∑ j, g j := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => single _ _ (fun h => right h) (fun _ _ h h' => other h h')

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D]

open Flags

namespace FlagView

variable (d : FlagView E Y D) [Fintype P] [Fintype D] {K : Type} [Field K]

theorem row (f : St K E Y) (hc : Chamber E Y (a ++ x :: b)) :
    (∑ s : Full D, Flags.incidence K s.val (d.pack (a++b)) * d.write K f s) =
      ∑ y, (-1 : K)^(b.length+1) * f.val (a ++ y :: b) := by
  apply partial_sum (fun s y => Chamber E Y (a ++ y :: b) ∧ d.pack (a ++ y :: b) = s.val)
  · intro s hn
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨t,ht,he⟩ := d.write_support hv
    have h := ((incidence_ne K).mp hu).sub
    rw [← he] at h
    obtain ⟨y,rfl⟩ := d.complete hc ht h
    exact ⟨y,ht,he⟩
  · intro y hn
    have h := (mem_top.mp f.property).support (mul_ne_zero_iff.mp hn).2
    exact ⟨⟨_,d.valid h⟩,h,rfl⟩
  · intro s y z hy hz
    have he := d.pack_injective hy.1 hz.1 (hy.2.trans hz.2.symm)
    exact (List.cons.inj (List.append_cancel_left he)).1
  · exact fun _ _ _ hs ht => Subtype.ext (hs.2.symm.trans ht.2)
  · intro s y hy
    rw [d.write_at f hy.1 s hy.2,← hy.2,d.incidence K hy.1]

theorem boundary (f : St K E Y) (t : Full D) :
    (∑ s : Full D, Flags.incidence K s.val t.val * d.write K f s) = 0 := by
  by_contra hn
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨u,ht,he⟩ := d.write_support hv
  have h := (incidence_ne K).mp hu
  rw [← he] at h
  obtain ⟨a,x,b,rfl,he'⟩ := d.remove ht (s := t) h
  rw [he',d.row f ht,← mul_sum,(mem_top.mp f.property).panel,mul_zero] at hn
  exact hn rfl

end FlagView

end
end CommutingLifts.LieVertices.Relative
