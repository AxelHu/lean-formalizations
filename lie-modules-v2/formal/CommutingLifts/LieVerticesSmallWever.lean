module

public import CommutingLifts.LieVerticesSmallComb

/-!
# The Dynkin–Specht–Wever square in the paper's cycle convention

The bracket operator is multiplication on the right by the actual
Dynkin element under the faithful word map. We prove the scalar
identity before making any assumption on the characteristic.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Word MonoidAlgebra

section
variable {A K : Type} [CommRing K]

theorem right_comb (l : List A) (x : W K A) (hx : atWord [] x = 0) :
    bracketWords (x * comb K l) = bracket (bracketWords x) (comb K l) ∧
    atWord [] (x * comb K l) = 0 := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp [comb,bracket]
  | append_singleton l a ih =>
    have ha (y : W K A) (hy : atWord [] y = 0) :
        bracketWords (y * letterWord K [a]) = bracket (bracketWords y) (letterWord K [a]) := by
      rw [append_atom,hy,zero_smul,add_zero]
    by_cases hl : l = []
    · rw [hl]
      exact ⟨ha x hx,(empty_append x a).1⟩
    obtain ⟨h₁,h₂⟩ := ih x hx
    obtain ⟨h₃,h₄⟩ := ih (x * letterWord K [a]) (empty_append x a).1
    have hm : x * comb K (l ++ [a]) =
        x * comb K l * letterWord K [a] - x * letterWord K [a] * comb K l := by
      rw [comb_concat hl,bracket,mul_sub,← mul_assoc,← mul_assoc]
    rw [hm,map_sub,map_sub,ha _ h₂,h₁,h₃,ha _ hx,h₄,(empty_append (x * comb K l) a).1,
      sub_self,comb_concat hl,jac]
    exact ⟨rfl,rfl⟩

theorem comb_scalar (l : List A) :
    bracketWords (comb K l) = l.length • comb K l := by
  induction l using List.reverseRecOn with
  | nil => rw [comb,map_zero,smul_zero]
  | append_singleton l a ih =>
    by_cases hl : l = []
    · rw [hl]
      change bracketWords (letterWord K [a]) = 1 • letterWord K [a]
      rw [bracket_word,one_smul]
      rfl
    have h : atWord [] (letterWord K [a]) = 0 := by simp
    have he : comb K (l ++ [a]) = comb K l * letterWord K [a] -
        letterWord K [a] * comb K l := comb_concat hl a
    rw [he,map_sub,append_atom,empty_comb,zero_smul,add_zero,ih,
      (right_comb l _ h).1,bracket_word]
    change bracket (l.length • comb K l) (letterWord K [a]) -
      bracket (letterWord K [a]) (comb K l) = _
    rw [skew (letterWord K [a]),sub_neg_eq_add,List.length_append,List.length_singleton,
      add_smul,one_smul]
    simp only [bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

end

variable {K : Type} [Field K] {n : ℕ}

theorem bracket_spell (hn : 1 ≤ n) (x : GroupRing K n) :
    spell (standard n) (x * omegaElement K n) =
      bracketWords (spell (standard n) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [Word.left, Word.omega hn, subst_comb, spell_atom, bracket_word]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,map_add]
  | smul r x hx => rw [Algebra.smul_mul_assoc,map_smul,hx,map_smul,map_smul]

theorem dynkin_square (K : Type) [Field K] (hn : 1 ≤ n) :
    omegaElement K n * omegaElement K n = (n : K) • omegaElement K n := by
  apply spell_faithful
  rw [bracket_spell hn, map_smul, Word.omega hn, comb_scalar,
    Nat.cast_smul_eq_nsmul, standard, length_initial]

end
end CommutingLifts.LieVertices.Small
