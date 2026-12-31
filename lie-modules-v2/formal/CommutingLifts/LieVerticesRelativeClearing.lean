module
public import CommutingLifts.LieVerticesRelativeStar

/-!
# Removing a dominated vertex by a boundary, including the augmented degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A : Type} [PartialOrder P] [AddCommGroup A] {S T W : Set P}
    {x y z : P} {a b : List P} {n : ℕ} {f g : List P → A}


theorem chains_mono (hs : S ⊆ T) : Chains A S n ≤ Chains A T n := by
  intro k hk a hn
  obtain ⟨⟨hp,hw⟩,hl⟩ := hk hn
  exact ⟨⟨hp,fun x hx => hs (hw x hx)⟩,hl⟩

variable [Fintype P]

theorem vanish_by_deletion (hf : f ∈ Chains A S n) (hd : deletion f = 0)
    (hy : y ∈ a) (H : ∀ (i : ℕ) (z : P), z ≠ y →
      f ((a.erase y).take i ++ z :: (a.erase y).drop i) = 0) : f a = 0 := by
  by_contra hn
  have ha := (hf hn).1
  have hw : y ∉ a.erase y := ha.1.nodup.not_mem_erase
  rcases List.erase_eq_iff.mp (rfl : a.erase y = a.erase y) with he|⟨b,c,_,he,ht⟩
  · exact he.1 hy
  have hi : b.length ≤ (a.erase y).length := by rw [ht,List.length_append]; omega
  have hh : (a.erase y).take b.length ++ y :: (a.erase y).drop b.length = a := by
    rw [ht,List.take_left,List.drop_left,← he]
  have hx := unique_slot hf hw H b.length hi (hh.symm ▸ ha)
  rw [hd,Pi.zero_apply,hh] at hx
  have hh' := congrArg (fun r : A => (-1 : ℤ)^b.length • r) hx
  rw [smul_zero,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at hh'
  exact hn hh'.symm

theorem clear_star (hf : f ∈ Chains A S n) (hd : deletion f = 0) (hy : y ∈ S)
    (Q : List P → Prop) (hQ : ∀ a, Q a → Q (a.erase y))
    (hI : ∀ a i z, Q a → Q (a.take i ++ z :: a.drop i))
    (hc : ∀ a, flag S a → Q a → ∀ z ∈ a, z ≤ y ∨ y ≤ z) :
    ∀ a, Q a → (f - deletion (star S y f)) a = 0 := by
  let r := f - deletion (star S y f)
  have hr : r ∈ Chains A S n :=
    Submodule.sub_mem _ hf ((ordered_flag S).previous (star_mem hf y))
  have hz : deletion r = 0 := by
    unfold r
    rw [deletion_sub,hd,
      (ordered_flag S).square (star_mem hf y),sub_zero]
  have ha (a : List P) (hq : Q a) (hn : y ∉ a) : r a = 0 := by
    by_contra he
    have hh := (hr he).1
    exact he (sub_eq_zero.mpr (star_at hf hy hh hn (hc a hh hq)).symm)
  intro a hq
  by_cases hn : y ∈ a
  · by_contra he
    apply he
    apply vanish_by_deletion hr hz hn
    intro i z hzy
    apply ha _ (hI _ i z (hQ a hq))
    rw [insert_mem]
    exact not_or.mpr ⟨Ne.symm hzy,(hr he).1.1.nodup.not_mem_erase⟩
  exact ha a hq hn

end Simplicial

end
end CommutingLifts.LieVertices.Relative
