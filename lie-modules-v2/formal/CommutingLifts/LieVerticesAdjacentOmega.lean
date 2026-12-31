module
public import CommutingLifts.LieVerticesAdjacentTest

/-!
# Evaluating the Dynkin operator along inverse initial cycles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent

variable {α K : Type} [Field K] {d n : ℕ} {o : Ops α} {g : ℕ → α}

def turn (o : Ops α) (d : ℕ) (g : ℕ → α) : ℕ → α
  | 0 => o.one d
  | m+1 => o.mul d (g (m+1)) (turn o d g m)

def ds (o : Ops α) (d : ℕ) (g : ℕ → α) : ℕ → α
  | 0 => o.one d
  | m+1 => o.mul d (ds o d g m) (o.plus (o.one d) (o.neg (turn o d g (m+1))))

variable [DecidableEq α] (r : Realizes K o d) (h : coxeter o d n g = true)

theorem read_turn (m : ℕ) (hm : m < n) :
    r.read (turn o d g m) = algebra r h (monomial K (cycle n (m+1))) := by
  induction m with
  | zero => rw [turn,r.one,initial hm,monomial,map_one,map_one]
  | succ m ih =>
    rw [turn,r.mul,ih (by omega),step (by omega) hm,← generator r h (by omega) hm]
    simp only [monomial, map_mul]

theorem read_ds (m : ℕ) (hm : m < n) :
    r.read (ds o d g m) = algebra r h (omegaAux K n m) := by
  induction m with
  | zero => rw [ds,r.one,omegaAux,map_one]
  | succ m ih =>
    rw [ds,r.mul,ih (by omega),r.plus,r.one,r.neg,read_turn r h _ hm,
      omegaAux,map_mul,map_sub,map_one,sub_eq_add_neg]

theorem exact_rank {m : ℕ} (q : Factors α) (hn : 1 ≤ n)
    (hq : q.test o d m (ds o d g (n-1)) = true) :
    (algebra r h (omegaElement K n)).rank = m := by
  have hr := q.correct r hq
  rwa [read_ds r h _ (by omega)] at hr

end Packed

end LieVertices

end
end CommutingLifts
