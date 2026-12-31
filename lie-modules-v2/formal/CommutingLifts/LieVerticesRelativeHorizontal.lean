module
public import CommutingLifts.LieVerticesRelativeCycles

/-!
# The horizontal panel equations on either side of a cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

theorem transport_sum {P Q A : Type} [Fintype P] [Fintype Q] [AddCommGroup A]
    {f : P → A} {g : Q → A} (u : P → Q) (d : Q → P)
    (up : ∀ x, f x ≠ 0 → d (u x) = x ∧ g (u x) = f x)
    (down : ∀ y, g y ≠ 0 → u (d y) = y ∧ f (d y) = g y) :
    ∑ x, f x = ∑ y, g y := by
  have restrict {X : Type} [Fintype X] (h : X → A) :
      ∑ x, h x = ∑ x ∈ univ.filter (fun x => h x ≠ 0), h x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    next he => exact not_not.mp he
  rw [restrict f,restrict g]
  refine sum_nbij' u d ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hh := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,(up x hh).2.symm ▸ hh⟩
  · intro y hy
    have hh := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,(down y hh).2.symm ▸ hh⟩
  · exact fun x hx => (up x (mem_filter.mp hx).2).1
  · exact fun y hy => (down y (mem_filter.mp hy).2).1
  · exact fun x hx => (up x (mem_filter.mp hx).2).2.symm

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

omit [OrderBot P] [Geometry P] [Fintype P] in
theorem raise_insert (x : P) (b c : List P) (t : P) :
    raiseBy x (b ++ t :: c) = raiseBy x b ++ (x ⊔ t) :: raiseBy x c := by
  simp [raiseBy]

theorem Cut.right_sum (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hx : Side E H x)
    (hb : ∀ z ∈ b, x ⊓ H ≤ z ∧ z ≤ H) (hc : ∀ z ∈ c, x ⊓ H ≤ z ∧ z ≤ H) :
    ∑ t, load E H Y f a x (b ++ t :: c) =
    ∑ z : P, f ((a ++ x :: raiseBy x b) ++ z :: raiseBy x c) := by
  refine transport_sum (x ⊔ ·) (· ⊓ H) ?_ ?_
  · intro t hn
    have hg := load_sound E H Y f hn
    have ht := hg.interval (z := t) (by simp)
    refine ⟨(h.lift hx ht.1 ht.2).2,?_⟩
    simp only [load,ite_eq_left hg,splice,raise_insert,List.append_assoc,List.cons_append]
  · intro z hn
    obtain ⟨hw,hs,_⟩ := walk_insert.mp (hf hn).walk
    have hz : x ≤ z := (hw.bounds (y := x) (by simp)).2.trans hs.le
    have he := h.recover hx hz hs.high
    refine ⟨he,?_⟩
    have hall : ∀ w ∈ b ++ (z ⊓ H) :: c, x ⊓ H ≤ w ∧ w ≤ H := by
      intro w hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact hb w hw'
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact ⟨inf_le_inf_right _ hz,inf_le_right⟩
      exact hc w hw'
    rw [← h.read_splice hy hf ha hx hall,splice,raise_insert,he,List.append_assoc,List.cons_append]

theorem Cut.left_sum (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hv : v ≤ H) (hb : Inside H b)
    (hx : Side E H x) (hc : ∀ z ∈ c, x ⊓ H ≤ z ∧ z ≤ H) :
    ∑ t, load E H Y f (a ++ t :: v :: b) x c =
    ∑ t : P, f (a ++ t :: v :: (b ++ x :: raiseBy x c)) := by
  apply sum_congr rfl
  intro t _
  by_cases ht : t ≤ H
  · have he : Inside H (a ++ t :: v :: b) :=
      inside_append.mpr ⟨ha,inside_cons.mpr ⟨ht,inside_cons.mpr ⟨hv,hb⟩⟩⟩
    rw [← h.read_splice hy hf he hx hc,splice,List.append_assoc]
    rfl
  · have h₁ : load E H Y f (a ++ t :: v :: b) x c = 0 := by
      by_contra hn
      exact ht ((load_sound E H Y f hn).inside t (by simp))
    rw [h₁]
    by_contra hn
    have hw := (walk_insert.mp (hf (Ne.symm hn)).walk).2.2
    exact ht ((walk_cons.mp hw).1.le.trans hv)

end
end CommutingLifts.LieVertices.Relative
