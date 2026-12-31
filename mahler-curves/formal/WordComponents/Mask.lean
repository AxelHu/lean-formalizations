import WordComponents.PairRates
import WordComponents.Merge

/-! Block lengths divisible by 25. The record hides only the distinction
between two fixed words, independently on each block. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

theorem bit_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

theorem pair_card (n : ℕ) : Fintype.card (PairWord n) = 4^n := by
  change Fintype.card (Bits n × Bits n) = _
  rw [Fintype.card_prod,bit_card,← mul_pow]
  norm_num

theorem pair_info (n : ℕ) : info (id : PairWord n → PairWord n) = n * log 4 := by
  rw [full_info,pair_card,Nat.cast_pow,Nat.cast_ofNat,log_pow]

def mlen : ℕ → ℕ
  | 0 => 0
  | k+1 => 25 + mlen k

theorem mlen_eq (k : ℕ) : mlen k = k*25 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mlen,ih,Nat.succ_mul,Nat.add_comm]

abbrev Block := PairWord 25

def reveal (u v : Block) : (k : ℕ) → PairWord (mlen k) → List Block
  | 0, _ => []
  | k+1, w =>
    let t := (catEquiv 25 (mlen k)).symm w
    merge u v t.1 :: reveal u v k t.2

variable {u v : Block}

theorem reveal_cat (u v : Block) (k : ℕ) (a : Block) (b : PairWord (mlen k)) :
    reveal u v (k+1) (cat a b) = merge u v a :: reveal u v k b := by
  change reveal u v (k+1) (catEquiv 25 (mlen k) (a,b)) = _
  rw [reveal]
  simp

theorem reveal_info (u v : Block) (k : ℕ) :
    info (reveal u v k) ≤ k * info (merge u v) := by
  induction k with
  | zero =>
    refine (info_mono (Y := id) (fun i j h => congrArg _ h)).trans ?_
    rw [pair_info,mlen,Nat.cast_zero,zero_mul,zero_mul]
  | succ k ih =>
    have hh : info (reveal u v (k+1) ∘ catEquiv 25 (mlen k)) ≤
        info (MahlerCurves.both (merge u v) (reveal u v k)) := by
      apply info_mono
      intro a b he
      rw [Function.comp_apply,Function.comp_apply,cat_map,cat_map,reveal_cat,reveal_cat,
        (Prod.mk.inj he).1,(Prod.mk.inj he).2]
    rw [info_both] at hh
    refine (info_pull (catEquiv 25 (mlen k)) (reveal u v (k+1))).symm.le.trans
      (hh.trans ?_)
    push_cast
    linarith

theorem zero_unique (i j : PairWord (mlen 0)) : i = j :=
  Subsingleton.elim (α := PairWord 0) i j

theorem reveal_graph (hu : onQ u = onQ v) (k : ℕ) (i j : PairWord (mlen k))
    (h : reveal u v k i = reveal u v k j) : onQ i = onQ j := by
  induction k with
  | zero => rw [zero_unique i j]
  | succ k ih =>
    obtain ⟨⟨a,c⟩,rfl⟩ := (catEquiv 25 (mlen k)).surjective i
    obtain ⟨⟨b,d⟩,rfl⟩ := (catEquiv 25 (mlen k)).surjective j
    simp only [cat_map,reveal_cat,List.cons.injEq] at h
    change onQ (cat a c) = onQ (cat b d)
    rw [cat_Q,cat_Q,ih c d h.2]
    rcases merge_cases h.1 with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [he]
    · rw [hu]
    · rw [hu]

end WordComponents
