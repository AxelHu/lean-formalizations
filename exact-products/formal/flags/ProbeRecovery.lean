import RankSchedule

/-!
The decoder needs the grid of budgets, the slope, the accuracy
parameter and the measured real numbers. In particular the list
length and all column ranks are unknown to the decoder.
-/

noncomputable section
namespace FlagRecovery.Probe
open Greedy

def paid (G : Set Budget) (s δ : ℝ) (f : Budget → ℝ) (k : ℕ) : Set ℝ :=
  {v | ∃ z ∈ G, (k:ℝ)-δ/2 ≤ f z ∧ z.weigh s = v}

def recoverList (G : Set Budget) (s δ : ℝ) (f : Budget → ℝ) :=
  let P := paid G s δ f
  let n := sSup {k | (P k).Nonempty}
  (List.range n).map fun k => sInf (P (k+1)) - sInf (P k)

namespace Menu.Tests
variable {M : Menu} {G : Set Budget} {s δ : ℝ} {W : List ℝ}
    (T : M.Tests G s δ) (slope : 1 ≤ s)
    (grid : ∀ z k, M.allowed z k → z ∈ G)

include grid in
theorem detect (small : δ ≤ 1) (peak : ∃ z, M.allowed z M.limit) :
    sSup {k | (T.bills k).Nonempty} = M.limit := by
  obtain ⟨z,ok⟩ := peak
  have g : IsGreatest {k | (T.bills k).Nonempty} M.limit :=
    ⟨⟨_, z,grid _ _ ok,T.hit (grid _ _ ok) (M.obtain_rank _ ok),rfl⟩,
      fun _ h => T.cap small h⟩
  exact g.csSup_eq

include slope grid in
theorem read_one {K L : List ℝ} {w : ℝ} (h : Schedule M s (K ++ w::L))
    (scale : T.step*w*δ ≤ 1) :
    sInf (T.bills (K.length+1)) - sInf (T.bills K.length) = w := by
  obtain ⟨z,hz,ez⟩ := h.initial K (w::L) rfl
  have split : K ++ w::L = (K ++ [w]) ++ L := by simp
  obtain ⟨y,hy,ey⟩ := h.initial (K ++ [w]) L split
  have a := List.pairwise_append.mp h.sorted.1
  have lo : ∀ x ∈ K, x ≤ w := fun x hx => a.2.2 x hx _ List.mem_cons_self
  have pw := h.sorted.2 w (List.mem_append_right _ List.mem_cons_self)
  have hi := (List.pairwise_cons.mp a.2.1).1
  let P : M.Prefix s w K (w::L) :=
    ⟨slope,pw,h.sorted,lo,by simpa using hi,z,hz,ez,h.dominates⟩
  rw [split] at h
  have left : ∀ x ∈ K ++ [w], x ≤ w := by
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact lo x m
    simpa using (List.mem_singleton.mp m).le
  let Q : M.Prefix s w (K ++ [w]) L :=
    ⟨slope,pw,h.sorted,left,hi,y,hy,ey,h.dominates⟩
  exact T.recover P Q (grid _ _ P.good) (grid _ _ Q.good) scale scale

include slope grid in
theorem read_list (small : δ ≤ 1) (h : Schedule M s W) (num : W.length = M.limit)
    (scale : ∀ w ∈ W, T.step*w*δ ≤ 1) :
    recoverList G s δ T.sample = W := by
  obtain ⟨z,hz,_⟩ := h.initial W [] (by simp)
  rw [num] at hz
  unfold recoverList
  change (List.range (sSup {k | (T.bills k).Nonempty})).map
    (fun k => sInf (T.bills (k+1)) - sInf (T.bills k)) = W
  rw [T.detect grid small ⟨z,hz⟩, ← num]
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_map, List.getElem_range]
  have split : W = W.take i ++ W[i]::W.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have u := T.read_one slope grid (show Schedule M s (W.take i ++ W[i]::W.drop (i+1)) by
    rw [← split]; exact h) (scale _ (List.getElem_mem _))
  rw [List.length_take,min_eq_left hi.le] at u
  exact u

end Menu.Tests

namespace Columns
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {s δ : ℝ} {G : Set Budget}
    (c : ι → Budget) (v : ι → V) (S : Finset ι)

/-- Recover the ranks of all columns below each cutoff, simultaneously,
from approximate readings of the two-price value at the test budgets. -/
theorem all_ranks (T : (options c v S).Tests G s δ) (slope : 1 ≤ s)
    (small : δ ≤ 1) (grid : ∀ R ⊆ S, total c R ∈ G)
    (pos : ∀ i ∈ S, 0 < price c s i)
    (scale : ∀ i ∈ S, T.step*price c s i*δ ≤ 1) (x : ℝ) :
    count (recoverList G s δ T.sample) x = rk v (cut (price c s) S x) := by
  obtain ⟨W,h,len,rank,mem⟩ := schedule c s v S pos
  have g : ∀ z k, (options c v S).allowed z k → z ∈ G := by
    rintro _ _ ⟨R,r,_,_,rfl⟩
    exact grid _ r
  have u : ∀ w ∈ W, T.step*w*δ ≤ 1 := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem _ hw
    exact scale _ hi
  rw [T.read_list slope g small h len u]
  exact rank x

end Columns
end FlagRecovery.Probe
