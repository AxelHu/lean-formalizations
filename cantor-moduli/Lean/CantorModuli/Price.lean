module
public import CantorModuli.Forest

/-!
# An integer monotone for exact linear restrictions
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

variable {K : Type*} [Field K] {S T : Forest}
variable {n : ℕ} {p q : ℕ → ℕ} {a : S.Charges} {b : T.Charges}

theorem pruning (source : S.Prices p q n a) (target : T.Prices p q n b)
    (F : Maps S T K) (htop : Nonempty (T.vertex 0))
    (cheap : ∑ v, a 0 v ≤ ∑ w, (b 0 w-1)) (i : ℕ) (hi : i ≤ n) :
    ∃ x : T.Covectors K, (T.active x i).Nonempty ∧
      ∑ v ∈ S.active (pull F x) i, a i v ≤ ∑ w ∈ T.active x i, (b i w-1) := by
  induction i with
  | zero =>
    refine ⟨0,?_,?_⟩
    · rw [T.active_zero]
      exact univ_nonempty
    rw [S.active_zero,T.active_zero]
    exact cheap
  | succ i ih =>
    obtain ⟨x,hx,h⟩ := ih (by omega)
    let s := S.active (pull F x) i
    let t := T.active x i
    have e := ((source.upper_total hi s).trans
      (Nat.mul_le_mul_left (p i) h)).trans_lt (target.lower_total hi hx)
    have hl := Nat.lt_of_mul_lt_mul_left e
    obtain ⟨z,hz,hz'⟩ := weighted_active (S.children s) (T.children t) (F i)
      (a (i+1)) (b (i+1)) (fun w _ => target.pos _ hi w) hl
    let y := Function.update x i z
    have he : ∀ j < i, y j = x j := fun j hj => Function.update_of_ne hj.ne z x
    have he' : y i = z := Function.update_self _ _ _
    have hS : S.active (pull F y) (i+1) =
        (S.children s).filter (fun w => F i w z ≠ 0) := by
      rw [S.active_succ,S.active_congr (x := pull F y) (y := pull F x) i
        (by
          intro j hj
          change (fun v => F j v (y j)) = fun v => F j v (x j)
          rw [he j hj])]
      simp only [pull,he',s]
    have hT : T.active y (i+1) = (T.children t).filter (fun i => z i ≠ 0) := by
      rw [T.active_succ,T.active_congr i he,he']
    refine ⟨y,hT.symm ▸ hz,?_⟩
    rw [hS,hT]
    exact hz'

theorem Converts.obstruction {F : Maps S T K} {D : T.vertex n → S.vertex n → K}
    (h : Converts n F D) (source : S.Prices p q n a) (target : T.Prices p q n b)
    (ht : Nonempty (T.vertex 0)) :
    (∑ w, (b 0 w-1)) < ∑ v, a 0 v := by
  by_contra! cheap
  obtain ⟨x,⟨v,hv⟩,low⟩ := pruning source target F ht cheap n le_rfl
  simp only [source.leaf,target.leaf,Nat.sub_self,sum_const_zero,sum_const,
    smul_eq_mul,mul_one, nonpos_iff_eq_zero,card_eq_zero] at low
  apply (mem_filter.mp hv).2
  rw [h x v]
  refine sum_eq_zero fun w _ => ?_
  have hz : S.evaluate (pull F x) n w = 0 := by
    by_contra hn
    have hmem : w ∈ S.active (pull F x) n := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [low] at hmem
    exact notMem_empty _ hmem
  rw [hz,mul_zero]

/-- A single target root yields monotonicity of its price without a
root-count correction. The source may have arbitrarily many roots. -/
theorem Converts.monotone {F : Maps S T K} {D : T.vertex n → S.vertex n → K}
    (h : Converts n F D) (source : S.Prices p q n a) (target : T.Prices p q n b)
    (one : Fintype.card (T.vertex 0) = 1) : (∑ w, b 0 w) ≤ ∑ v, a 0 v := by
  have h₀ : Nonempty (T.vertex 0) := Fintype.card_pos_iff.mp (by omega)
  have ob := h.obstruction source target h₀
  have eq : (∑ w, b 0 w) = (∑ w, (b 0 w-1)) + 1 := by
    have e (w : T.vertex 0) : b 0 w = b 0 w - 1 + 1 := by
      have := target.pos 0 (Nat.zero_le n) w
      omega
    conv => lhs; arg 2; ext w; rw [e w]
    simp [sum_add_distrib,one]
  omega

end CantorModuli.Tree
