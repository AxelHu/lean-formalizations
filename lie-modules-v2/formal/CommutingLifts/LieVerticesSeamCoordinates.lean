module
public import CommutingLifts.LieVerticesSeamReduced

/-!
# Cohomology coordinates factor exactly at a complement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags
open Cut

variable {D : Type} [Lattice D] [Fintype D] {l z r : D} {K : Type} [Field K]

namespace Complement

variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r)

variable {t : Complement l z r → ℤ} {n : ℤ}
    (ha : ∀ y, (A y).Single (t y)) (hb : ∀ y, (B y).Single (n-t y))

theorem clean (y : Complement l z r) {f : Chain l y.val → K} {g : Chain y.val r → K}
    (hf : (A y).Clean f) (hg : (B y).Clean g) :
    (glue hl hr anti A B).Clean (stitch f g) := by
  intro v
  obtain ⟨i,_,hi,he⟩ := (glue hl hr anti A B).points v
  by_cases h : hits y ((glue hl hr anti A B).mate v)
  · have hp :=
      Layer.point_hit (hit := hits) (unique anti) up
        (Gap.voidLayer hl hr) (fun y => Cut.product (A y) (B y)) h
    exact clean_pair _ _ h (hp.symm.trans hi) he.mem hf hg
  · exact dite_eq_right h

theorem at_joint (y : Complement l z r) (f : H K l y.val) (g : H K y.val r)
    (x : (A y).cells) (v : (B y).cells) :
    (glue hl hr anti A B).coordinates K (concentration hl hr anti A B t ha hb)
      (pair f g) (combine hl hr anti A B ⟨y,x,v⟩) =
      (A y).coordinates K (ha y) f x * (B y).coordinates K (hb y) g v := by
  obtain ⟨u,hu,rfl⟩ := (A y).clean_class (ha y) f
  obtain ⟨w,hw,rfl⟩ := (B y).clean_class (hb y) g
  rw [pair_apply]
  unfold q
  erw [Rule.at_cell (glue hl hr anti A B) _ _ (woven u w) (clean hl hr anti A B y hu hw),
      Rule.at_cell (A y) _ _ u hu,Rule.at_cell (B y) _ _ w hw]
  exact stitch_apply u.val w.val x.val v.val

theorem off_joint {y a : Complement l z r} (hne : y ≠ a) (f : H K l y.val)
    (g : H K y.val r) (x : (A a).cells) (v : (B a).cells) :
    (glue hl hr anti A B).coordinates K (concentration hl hr anti A B t ha hb)
      (pair f g) (combine hl hr anti A B ⟨a,x,v⟩) = 0 := by
  obtain ⟨u,hu,rfl⟩ := (A y).clean_class (ha y) f
  obtain ⟨w,hw,rfl⟩ := (B y).clean_class (hb y) g
  rw [pair_apply]
  unfold q
  erw [Rule.at_cell (glue hl hr anti A B) _ _ (woven u w) (clean hl hr anti A B y hu hw)]
  have miss : ¬hits y (concat x.val v.val) :=
    fun h => hne (unique anti h (show hits a _ from seam x.val v.val))
  exact dite_eq_right miss
end Complement
end Flags

end LieVertices

end
end CommutingLifts
