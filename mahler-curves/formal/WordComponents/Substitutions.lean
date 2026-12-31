import WordComponents.PairWords

/-! Two explicit pairs of words of length 25. The comparison of their
second columns is strict at every positive argument. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

def T0 : ℤ[X] := 1-X^3-X^5-X^6-X^7
def T1 : ℤ[X] := T0 + X^12 + X^13 + X^17

def pattern (l : List ℕ) : Bits 25 := fun i => decide (i.val ∈ l)

def U0 : PairWord 25 := (pattern [1,2,6,8,9,10,11,12],pattern [0])
def V0 : PairWord 25 := (pattern [0,3,5,7,14],pattern [3,5,6,7])
def U1 : PairWord 25 := (pattern [1,2,6,8,9,10,11,14,19,21,24],pattern [0,12,13,17])
def V1 : PairWord 25 := (pattern [0,3,5,7,15,16,17,18,20,22,23],pattern [3,5,6,7])

theorem first_pair :
    bitsPoly U0.1 - bitsPoly V0.1 = -(Q*T0) ∧ bitsPoly U0.2 - bitsPoly V0.2 = T0 := by
  simp [U0,V0,bitsPoly,Fin.sum_univ_succ,pattern,bit]
  unfold T0 Q
  constructor <;> ring

theorem second_pair :
    bitsPoly U1.1 - bitsPoly V1.1 = -(Q*T1) ∧ bitsPoly U1.2 - bitsPoly V1.2 = T1 := by
  simp [U1,V1,bitsPoly,Fin.sum_univ_succ,pattern,bit]
  unfold T1 T0 Q
  constructor <;> ring

theorem pair_graph {p : ℤ[X]} {u v : PairWord 25}
    (h : bitsPoly u.1 - bitsPoly v.1 = -(Q*p) ∧ bitsPoly u.2 - bitsPoly v.2 = p) :
    onQ u = onQ v := by
  obtain ⟨ha,hb⟩ := h
  unfold onQ
  rw [← sub_eq_zero,add_sub_add_comm,← mul_sub,ha,hb,neg_add_cancel]

theorem alternatives {x : ℝ} (hx : 0 < x) :
    ∃ u v : PairWord 25, onQ u = onQ v ∧ val (bitsPoly u.2) x ≠ val (bitsPoly v.2) x := by
  have h : val T0 x < val T1 x := by
    simp only [T1,val,map_add,map_pow,aeval_X]
    linarith [show 0 < x^12 by positivity,show 0 < x^13 by positivity,
      show 0 < x^17 by positivity]
  have he {u v : PairWord 25} {p : ℤ[X]} (ht : bitsPoly u.2 - bitsPoly v.2 = p)
      (hp : val p x ≠ 0) : val (bitsPoly u.2) x ≠ val (bitsPoly v.2) x := by
    rw [← ht,val,map_sub] at hp
    exact sub_ne_zero.mp hp
  by_cases hn : val T0 x = 0
  · exact ⟨U1,V1,pair_graph second_pair,he second_pair.2 (hn ▸ h).ne'⟩
  · exact ⟨U0,V0,pair_graph first_pair,he first_pair.2 hn⟩

end WordComponents
