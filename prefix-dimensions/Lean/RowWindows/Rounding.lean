module
public import RowWindows.LinearTest

/-!
# Necessity of the repeated integer part for full-prefix targets

Each observation is an arbitrary linear map. It is specified by the
forms on target covectors obtained from its columns. The decoder
is a completely arbitrary matrix acting at the leaf site.
-/

@[expose] public section
namespace RowWindows.Compare
open scoped Classical
open Finset

variable {K : Type*} [Field K]

abbrev Observations (S T : Levels) (K : Type*) [Field K] :=
  ∀ i, S.vertex (i+1) → (T.vertex (i+1) → K) →ₗ[K] K

def pull {S T : Levels} (F : Observations S T K) (x : T.Covectors K) :
    S.Covectors K := fun i v => F i v (x i)

def width (a b : ℕ → ℕ) (C : ℕ) : ℕ → ℕ
  | 0 => C
  | i+1 => width a b C i * a i / b i

/-- The identities obtained by applying arbitrary covectors away
from the leaf site. They include the basis evaluations. -/
def Converts {S T : Levels} (n : ℕ) (F : Observations S T K)
    (D : T.vertex n → S.vertex n → K) : Prop :=
  ∀ (x : T.Covectors K) (v : T.vertex n),
    T.evaluate x n v = ∑ w, D v w * S.evaluate (pull F x) n w

theorem quotient_bound {s t w a b : ℕ} (hp : 0 < t) (h : s ≤ w*t) :
    s * a / (t*b) ≤ w * a / b := by
  have hi := Nat.mul_le_mul_right a h
  rw [Nat.mul_right_comm w t a] at hi
  have ht : s * a / (t*b) ≤ w*a*t/(t*b) := Nat.div_le_div_right hi
  rw [Nat.mul_comm (w*a) t,Nat.mul_div_mul_left _ _ hp] at ht
  exact ht

variable {S T : Levels}

theorem shrinking_test (F : Observations S T K)
    (C : ℕ) (h₀ : 0 < Fintype.card (T.vertex 0))
    (hC : Fintype.card (S.vertex 0) ≤ C * Fintype.card (T.vertex 0)) (n : ℕ) :
    ∃ x : T.Covectors K, (T.active x n).Nonempty ∧
     #(S.active (pull F x) n) ≤ width S.arity T.arity C n * #(T.active x n) := by
  induction n with
  | zero =>
    refine ⟨0,?_,?_⟩
    · rw [T.active_zero,← card_pos,card_univ]
      exact h₀
    · rw [S.active_zero,T.active_zero,card_univ,card_univ,width]
      exact hC
  | succ n ih =>
    obtain ⟨x,hx,h⟩ := ih
    let s := S.active (pull F x) n
    let t := T.active x n
    have ht : (T.children t).Nonempty := by
      rw [← card_pos,T.card_children]
      exact Nat.mul_pos (card_pos.mpr hx) (T.positive n)
    obtain ⟨z,hz,hz'⟩ := test_active (S.children s) (T.children t) ht (F n)
    let y := Function.update x n z
    have he : ∀ j < n, y j = x j := fun j hj => Function.update_of_ne hj.ne z x
    have he' : y n = z := Function.update_self _ _ _
    have hS : S.active (pull F y) (n+1) =
        (S.children s).filter (fun i => F n i z ≠ 0) := by
      rw [S.active_succ,S.active_congr (x := pull F y) (y := pull F x) n
        (by
          intro j hj
          change (fun v => F j v (y j)) = fun v => F j v (x j)
          rw [he j hj])]
      simp only [pull,he',s]
    have hT : T.active y (n+1) = (T.children t).filter (fun i => z i ≠ 0) := by
      rw [T.active_succ,T.active_congr n he,he']
    refine ⟨y,hT.symm ▸ hz,?_⟩
    rw [hS,hT,width]
    rw [S.card_children,T.card_children] at hz'
    exact hz'.trans (Nat.mul_le_mul_right _
      (quotient_bound (card_pos.mpr hx) h))

/-- No matrix restriction to full prefixes can beat the same rounding
bound as prefix-preserving partial functions. -/
theorem Converts.necessary {n C : ℕ} {F : Observations S T K}
    {D : T.vertex n → S.vertex n → K} (hc : Converts n F D)
    (h₀ : 0 < Fintype.card (T.vertex 0))
    (hC : Fintype.card (S.vertex 0) ≤ C * Fintype.card (T.vertex 0)) :
    0 < width S.arity T.arity C n := by
  obtain ⟨x,⟨v,hv⟩,h⟩ := shrinking_test F C h₀ hC n
  by_contra! hw
  have hnil : S.active (pull F x) n = ∅ := by
    rw [Nat.eq_zero_of_le_zero hw,zero_mul] at h
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  apply (mem_filter.mp hv).2
  rw [hc x v]
  refine sum_eq_zero fun w _ => ?_
  have hzero : S.evaluate (pull F x) n w = 0 := by
    by_contra hn
    have hm : w ∈ S.active (pull F x) n := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [hnil] at hm
    exact notMem_empty _ hm
  rw [hzero,mul_zero]

end RowWindows.Compare
