module
public import CommutingLifts.LieVerticesColumnCrossing
public import CommutingLifts.LieVerticesColumnPositions

/-!
# The triangular test for a tabloid label
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent Equiv Polytabloid

def prefixSum (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixSum w k + w[k]?.getD 0

def possible (n : ℕ) (e : Profile) (w : List ℕ) :=
  (List.range (n+1)).all fun k => decide (prefixSum w k ≤ cap (depth e) k n)

theorem prefix_card {n : ℕ} {w : List ℕ} (hw : w.sum = n) (k : ℕ) :
    Fintype.card ((Tableau.ofList w hw).TopRows k) = prefixSum w k := by
  rw [Tableau.top_count]
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [sum_range_succ,ih,prefixSum]
    congr 1
    change (if h : k < w.length then w.get ⟨k,h⟩ else 0) = _
    by_cases hk : k < w.length
    · simp [hk]
    · simp [hk]

theorem idx_inj {n : ℕ} : Function.Injective (idx (n := n)) := by
  intro x y he
  apply Subtype.ext
  rw [← idx_succ x,← idx_succ y,he]

theorem cross_cap {n : ℕ} (t : Tableau n) {e : Profile} {g : Sn n}
    (h : Depth (depth e) n) (hc : Cross t e g) (k : ℕ) :
    Fintype.card (t.TopRows k) ≤ cap (depth e) k n := by
  refine colour h (fun x => idx (g x.val)) (fun _ => idx_lt _) ?_
    (fun x => (t.row x.val).val) (fun x => x.property) ?_
  · intro x y hxy
    exact Subtype.ext (g.injective (idx_inj hxy))
  · intro x y hs he
    exact Subtype.ext (hc (Prod.ext (Fin.ext he) hs))

theorem possible_of_marker {K : Type} [Field K] {n : ℕ} {e : Profile} {w : List ℕ}
    (hw : w.sum = n) (h : Depth (depth e) n)
    {v : (Tableau.ofList w hw).SimpleQuot K} (hv : alternatingElt K n e • v ≠ 0) :
    possible n e w = true := by
  obtain ⟨g,hg⟩ := crossed _ h hv
  apply List.all_eq_true.mpr
  intro k _
  exact decide_eq_true ((prefix_card hw k) ▸ cross_cap _ h hg k)

end Packed

end LieVertices

end
end CommutingLifts
