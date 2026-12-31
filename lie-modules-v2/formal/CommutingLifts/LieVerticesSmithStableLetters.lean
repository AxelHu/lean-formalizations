module

public import CommutingLifts.LieVerticesSmithLetterSection

/-!
# Norms controlled by stable sets of letters

For every subgroup H and every H-stable set S of letters, |S|
kills the obstruction to integral norm surjectivity. In particular
a single fixed letter suffices, and the choice of all letters
gives the bound n with no assumption on H.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Word Dynkin Norms

variable {n : ℕ}

theorem select_move (g : Sn n) (a : Letter n) (x : A ℤ (Sn n)) :
    selectLetter (g a) (regular ℤ _ g x) = regular ℤ _ g (selectLetter a x) := by
  induction x using MonoidAlgebra.induction_on with
  | of t =>
    have he : ((standard n).map (g * t)).head? = some (g a) ↔
        ((standard n).map t).head? = some a := by
      change ((standard n).map (g ∘ t)).head? = _ ↔ _
      rw [← List.map_map]
      cases (standard n).map t with
      | nil => simp
      | cons b v => simp
    rw [regular_apply,← map_mul,selectLetter_of,selectLetter_of]
    simp only [he]
    split
    · rw [regular_apply,map_mul]
    rw [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul r x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]

variable (H : Subgroup (Sn n)) (S : Finset (Letter n))
    (hs : ∀ (g : H) (a : Letter n), a ∈ S → g.val a ∈ S)

include hs in
theorem selected_fixed {x : integralLie n} (hx : x ∈ fixed (sub (lieRep ℤ n) H)) :
    (∑ a ∈ S, selectLetter a x.val) ∈ fixed (sub (regular ℤ (Sn n)) H) := by
  intro g
  change regular ℤ _ g.val _ = _
  have hg : regular ℤ _ g.val x.val = x.val := congrArg Subtype.val (hx g)
  rw [map_sum]
  refine sum_bij' (fun a _ => g.val a) (fun a _ => g.val.symm a)
    (hs g) (hs g⁻¹) (fun a _ => g.val.symm_apply_apply a)
      (fun a _ => g.val.apply_symm_apply a) ?_
  intro a _
  rw [← select_move,hg]

include hs in
theorem stable_norm (hn : 1 ≤ n) {x : integralLie n} (hx : x ∈ fixed (sub (lieRep ℤ n) H)) :
    (S.card : ℤ) • x ∈ LinearMap.range (sub (lieRep ℤ n) H).norm := by
  obtain ⟨z,hz⟩ := regular_covered H (selected_fixed H S hs hx)
  refine ⟨⟨z * element ℤ n,z,rfl⟩,Subtype.ext ?_⟩
  rw [← norm_product H _ z _ rfl,hz,sum_mul]
  simp only [selected_inverse _ hn,sum_const]
  rw [Nat.cast_smul_eq_nsmul]
  rfl

theorem fixed_letter (hn : 1 ≤ n) (a : Letter n) (ha : ∀ g : H, g.val a = a) :
    fixed (sub (lieRep ℤ n) H) ≤ LinearMap.range (sub (lieRep ℤ n) H).norm := by
  intro x hx
  have hs : ∀ (g : H) (b : Letter n), b ∈ ({a} : Finset _) → g.val b ∈ ({a} : Finset _) := by
    intro g b hb
    rw [mem_singleton.mp hb,ha g,mem_singleton]
  simpa using stable_norm H {a} hs hn hx

theorem n_norm (hn : 1 ≤ n) {x : integralLie n} (hx : x ∈ fixed (sub (lieRep ℤ n) H)) :
    (n : ℤ) • x ∈ LinearMap.range (sub (lieRep ℤ n) H).norm := by
  have hc : (univ : Finset (Letter n)).card = n := by
    rw [card_univ,Fintype.card_coe,Nat.card_Icc]
    omega
  simpa only [hc] using stable_norm H univ (fun _ _ _ => mem_univ _) hn hx

end
end CommutingLifts.LieVertices.Smith
