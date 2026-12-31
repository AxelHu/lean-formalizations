module
public import CommutingLifts.LieVerticesWordLetters

/-!
# The word expansion of the Dynkin product with the stated cycle convention
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [Field K] {n m : ℕ}


def spell (l : List (Letter n)) : GroupRing K n →ₗ[K] W K (Letter n) :=
  mapDomainLinearMap K K fun g : Sn n => FreeMonoid.ofList (l.map g)

@[simp] theorem spell_atom (l : List (Letter n)) (g : Sn n) :
    spell l (monomial K g) = letterWord K (l.map g) := by
  change mapDomain _ (of K _ g) = _
  rw [of_apply, mapDomain_single]
  rfl

theorem spell_faithful : Function.Injective (spell (K := K) (standard n)) := by
  apply mapDomain_injective
  intro g h he
  have he' : (standard n).map g = (standard n).map h :=
    congrArg FreeMonoid.toList he
  exact Equiv.ext fun i => List.map_inj_left.mp he' i (complete _)

theorem right (l : List (Letter n)) (y : GroupRing K n) (g : Sn n) :
    spell l (y * monomial K g) = spell (l.map g) y := by
  induction y using MonoidAlgebra.induction_on with
  | of h =>
    rw [← map_mul (of K _) h g, spell_atom, spell_atom, List.map_map]
    rfl
  | add a b ha hb => rw [add_mul,map_add,map_add,ha,hb]
  | smul r a ha => rw [Algebra.smul_mul_assoc,map_smul,map_smul,ha]

theorem left (l : List (Letter n)) (g : Sn n) (y : GroupRing K n) :
    spell l (monomial K g * y) = subst g (spell l y) := by
  induction y using MonoidAlgebra.induction_on with
  | of h =>
    rw [← map_mul (of K _) g h, spell_atom, spell_atom, subst_word, List.map_map]
    rfl
  | add a b ha hb => rw [mul_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [Algebra.mul_smul_comm,map_smul,map_smul,map_smul,ha]

theorem spell_unit (l : List (Letter n)) :
    spell l (1 : GroupRing K n) = letterWord K l := by
  rw [← map_one (of K (Sn n)),spell_atom]
  exact congrArg _ (List.map_id _)

theorem rec_step (l : List (Letter n)) (m : ℕ) :
    spell l (omegaAux K n (m+1)) =
      spell l (omegaAux K n m) - spell (l.map (cycle n (m+2))) (omegaAux K n m) := by
  rw [omegaAux,mul_sub,mul_one,map_sub,right]

theorem outside (m : ℕ) (x : Letter n) (hx : m+1 < x.val) (l : List (Letter n)) :
    spell (l ++ [x]) (omegaAux K n m) =
      spell l (omegaAux K n m) * letterWord K [x] ∧
    spell (x :: l) (omegaAux K n m) =
      letterWord K [x] * spell l (omegaAux K n m) := by
  induction m generalizing l with
  | zero =>
    rw [omegaAux,spell_unit,spell_unit,spell_unit,concat,concat]
    exact ⟨rfl,rfl⟩
  | succ m ih =>
    have he : cycle n (m+2) x = x := by
      apply Subtype.ext
      have ht := cycle_apply (n := n) (j := m+2) ⟨by omega,by
        have := Finset.mem_Icc.mp x.property;omega⟩ x.val
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] at ht
      refine ht.trans ?_
      unfold turn
      split_ifs <;> omega
    have h := ih (by omega) l
    have g := ih (by omega) (l.map (cycle n (m+2)))
    simp only [rec_step,List.map_append,List.map_cons,List.map_nil,he,h.1,h.2,g.1,g.2,
      sub_mul,mul_sub,and_self]

theorem omega_initial (h : m+1 ≤ n) :
    spell (initial n (m+1) h) (omegaAux K n m) = comb K (initial n (m+1) h) := by
  induction m with
  | zero =>
    rw [omegaAux,spell_unit,initial,List.ofFn_succ,List.ofFn_zero]
    rfl
  | succ m ih =>
    have hh : m+1 ≤ n := by omega
    have hsep := outside (K := K) m (endLetter h) (Nat.lt_succ_self _)
      (initial n (m+1) hh)
    rw [rec_step, cycle_front h, snoc h, hsep.1, hsep.2, ih hh, comb_concat]
    · rfl
    intro e
    have he := length_initial hh
    rw [e] at he
    simp at he

theorem omega (hn : 1 ≤ n) :
    spell (standard n) (omegaElement K n) = comb K (standard n) := by
  cases n with
  | zero => omega
  | succ m => exact omega_initial le_rfl


end Word

end LieVertices

end
end CommutingLifts
