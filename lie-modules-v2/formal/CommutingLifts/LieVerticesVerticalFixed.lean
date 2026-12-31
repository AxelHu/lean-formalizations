module
public import CommutingLifts.LieVerticesGroupFibres
public import Mathlib.Algebra.CharP.Algebra

/-!
# Nonzero ideals have fixed vectors under an elementary abelian kernel in defining characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

structure Elementary (s : Section G H) (p : ℕ) : Prop where
  commute : ∀ a b : s.pr.ker, a.val * b.val = b.val * a.val
  exp : ∀ a : s.pr.ker, a.val ^ p = 1

private theorem last_power {R' : Type} [Ring R'] (x u : R') (hu : u ≠ 0)
    (n : ℕ) (hn : x^n * u = 0) : ∃ j, x^j * u ≠ 0 ∧ x * (x^j * u) = 0 := by
  induction n with
  | zero => exact (hu (by simpa using hn)).elim
  | succ n ih =>
    by_cases he : x^n * u = 0
    · exact ih he
    exact ⟨n,he,by rw [← mul_assoc,← pow_succ',hn]⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p] (h : s.Elementary p)

include h in
theorem unipotent (a : s.pr.ker) : (of K G a.val - 1)^p = 0 := by
  have : CharP A p := (algebraMap K A).charP_iff (algebraMap K A).injective p |>.mp inferInstance
  have ht := add_pow_char_of_commute p (Commute.one_right (of K G a.val - 1))
  rw [sub_add_cancel, ← map_pow, h.exp, map_one, one_pow] at ht
  exact add_right_cancel (ht.symm.trans (zero_add _).symm)

include h in
theorem fixed_on (I : Submodule A A) (u : I) (hn : u.val ≠ 0) (t : Finset s.pr.ker) :
    ∃ v ∈ I, v ≠ 0 ∧ ∀ a ∈ t, of K G a.val * v = v := by
  induction t using Finset.induction_on with
  | empty => exact ⟨u.val,u.property,hn,fun _ h => (notMem_empty _ h).elim⟩
  | @insert a t ha ih =>
    obtain ⟨v,hv,hv0,hvt⟩ := ih
    let x := of K G a.val - 1
    obtain ⟨j,hj,he⟩ := last_power x v hv0 p
      (by rw [show x^p = 0 from s.unipotent h a,zero_mul])
    refine ⟨x^j*v,I.smul_mem (x^j) hv,hj,?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact sub_eq_zero.mp (by simpa only [x,sub_mul,one_mul] using he)
    have hc : Commute (of K G b.val) (of K G a.val) := by
      change _ * _ = _ * _
      rw [← map_mul,← map_mul,h.commute]
    have hp : Commute (of K G b.val) (x^j) := (hc.sub_right (Commute.one_right _)).pow_right _
    rw [← mul_assoc,hp.eq,mul_assoc,hvt b hb]

include h in
theorem fixed_nonzero [Fintype G] (I : Submodule A A) (u : I) (hn : u.val ≠ 0) :
    ∃ v ∈ I, v ≠ 0 ∧ ∀ a : s.pr.ker, of K G a.val * v = v := by
  obtain ⟨v,hv,hv0,hf⟩ := s.fixed_on h I u hn univ
  exact ⟨v,hv,hv0,fun a => hf a (mem_univ _)⟩

end Section
end Fibre

end LieVertices

end
end CommutingLifts
