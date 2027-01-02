module
public import PrefixChoice.RigidCutoff

/-!
# The explicit grouped Taylor threshold for a sum of logarithms
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R]

namespace Grading

variable (G : Grading K R I)

variable {J : Type} {d : K}

theorem low_product (s : Finset J) (Q : J → R) (h : ∀ j, G.atMost d (Q j)) :
    G.atMost (s.card * d) (∏ j ∈ s, Q j) := by
  induction s using Finset.induction_on with
  | empty => simpa using G.low_one
  | @insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact G.low_prod (h j) ih

theorem prod_unit (s : Finset J) (Q : J → R) (h : ∀ j, IsUnit (Q j)) :
    IsUnit (∏ j ∈ s, Q j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj]
    exact (h j).mul ih

variable [Fintype J]

theorem log_num (Q L : J → R) (h : ∀ j, G.atMost d (Q j))
    (hL : ∀ j, Q j * G.D (L j) = G.D (Q j)) (j : J) :
    G.atMost (Fintype.card J * d) ((∏ i, Q i) * G.D (L j)) := by
  let Z : J → R := fun i => if i = j then G.D (Q j) else Q i
  have hz (i : J) : G.atMost d (Z i) := by
    unfold Z
    split
    · exact G.low_deriv (h j)
    · exact h i
  have he : (∏ i, Q i) * G.D (L j) = ∏ i, Z i := by
    rw [← prod_erase_mul _ Q (mem_univ j),mul_assoc,hL,← prod_erase_mul _ Z (mem_univ j)]
    have he' : ∏ i ∈ univ.erase j, Z i = ∏ i ∈ univ.erase j, Q i :=
      prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [he']
    simp [Z]
  rw [he]
  exact G.low_product _ _ hz

/-- The grouped coefficient test only reads weights at most
d(1 + number of logarithms × number of Euler factors). -/
theorem logarithms (P Q L : J → R) (l : List K) (hd : 0 ≤ d)
    (hp : ∀ j, G.atMost d (P j)) (hq : ∀ j, G.atMost d (Q j))
    (hu : ∀ j, IsUnit (Q j)) (hL : ∀ j, Q j * G.D (L j) = G.D (Q j))
    (hl : ∀ a ∈ l, a ≤ d)
    (hw : ∀ j i, G.coef i (P j) ≠ 0 → G.wt i ∈ l)
    (hc : G.beyond (d * (1 + Fintype.card J * (l.length : K))) (∑ j, P j * L j)) :
    ∑ j, P j * L j = 0 := by
  refine G.cutoff _ l P L (prod_unit univ Q hu) (G.low_product univ Q hq)
    (G.log_num Q L hq hL) hp hl (by positivity) hw ?_
  rw [Finset.card_univ,show d + (l.length : K) * (Fintype.card J * d) =
      d * (1 + Fintype.card J * (l.length : K)) by ring]
  exact hc

end Grading

end Taylor

end PrefixChoice.Rigid
