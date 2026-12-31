import CommutingLifts.LieVerticesRightFormula

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices

/-- Canonical H-left-coset words: a permutation of the six
letters normalized by the genuine cyclic translation of its first value. -/
def words : List (List ℕ) :=
  (List.range' 1 5).permutations.map (fun l=>0::l)

/-- Right multiplication by the inverse long cycle rotates
the last position to the start. Normalize by its actual first label. -/
def rawCycle (w:List ℕ):List ℕ:=w.getLast?.getD 0::w.dropLast
def phase (w:List ℕ):ℕ:=w.getLast?.getD 0
def step (w:List ℕ):List ℕ:=
  (rawCycle w).map (fun x=>(x+6-phase w)%6)

/-- Explicit finite certificate of the genuine normalized-word
long-cycle orbits. Each block will be checked separately. -/
def blocks : List (List (List ℕ)) :=
  [[[0, 1, 2, 3, 4, 5]],
   [[0, 1, 2, 3, 5, 4], [0, 2, 3, 4, 5, 1], [0, 5, 1, 2, 3, 4], [0, 2, 1, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 4, 3, 5]],
   [[0, 1, 2, 4, 5, 3], [0, 3, 4, 5, 1, 2], [0, 4, 1, 2, 3, 5], [0, 1, 5, 2, 3, 4], [0, 2, 3, 1, 4, 5], [0, 1, 3, 4, 2, 5]],
   [[0, 1, 2, 5, 3, 4], [0, 2, 3, 4, 1, 5], [0, 1, 3, 4, 5, 2], [0, 4, 5, 1, 2, 3], [0, 3, 1, 2, 4, 5], [0, 1, 4, 2, 3, 5]],
   [[0, 1, 2, 5, 4, 3], [0, 3, 4, 5, 2, 1], [0, 5, 2, 3, 4, 1], [0, 5, 4, 1, 2, 3], [0, 3, 2, 1, 4, 5], [0, 1, 4, 3, 2, 5]],
   [[0, 1, 3, 2, 5, 4], [0, 2, 3, 5, 4, 1], [0, 5, 1, 2, 4, 3], [0, 3, 2, 4, 5, 1], [0, 5, 2, 1, 3, 4], [0, 2, 1, 4, 3, 5]],
   [[0, 1, 3, 5, 2, 4], [0, 2, 3, 5, 1, 4], [0, 2, 4, 5, 1, 3], [0, 3, 5, 1, 2, 4], [0, 2, 5, 1, 3, 4], [0, 2, 4, 1, 3, 5]],
   [[0, 1, 3, 5, 4, 2], [0, 4, 5, 1, 3, 2], [0, 4, 2, 3, 5, 1], [0, 5, 3, 1, 2, 4], [0, 2, 1, 5, 3, 4], [0, 2, 4, 3, 1, 5]],
   [[0, 1, 4, 2, 5, 3], [0, 3, 4, 1, 5, 2], [0, 4, 1, 2, 5, 3], [0, 3, 1, 4, 5, 2], [0, 4, 1, 5, 2, 3], [0, 3, 1, 4, 2, 5]],
   [[0, 1, 4, 3, 5, 2], [0, 4, 5, 2, 1, 3], [0, 3, 1, 2, 5, 4], [0, 2, 5, 3, 4, 1], [0, 5, 1, 4, 2, 3], [0, 3, 2, 4, 1, 5]],
   [[0, 1, 4, 5, 2, 3], [0, 3, 4, 1, 2, 5]],
   [[0, 1, 4, 5, 3, 2], [0, 4, 5, 2, 3, 1], [0, 5, 3, 4, 1, 2], [0, 4, 3, 1, 2, 5], [0, 1, 5, 4, 2, 3], [0, 3, 4, 2, 1, 5]],
   [[0, 1, 5, 2, 4, 3], [0, 3, 4, 2, 5, 1], [0, 5, 2, 3, 1, 4], [0, 2, 1, 4, 5, 3], [0, 3, 5, 4, 1, 2], [0, 4, 1, 3, 2, 5]],
   [[0, 1, 5, 3, 2, 4], [0, 2, 3, 1, 5, 4], [0, 2, 4, 5, 3, 1], [0, 5, 1, 3, 4, 2], [0, 4, 3, 5, 1, 2], [0, 4, 2, 1, 3, 5]],
   [[0, 1, 5, 3, 4, 2], [0, 4, 5, 3, 1, 2], [0, 4, 2, 3, 1, 5]],
   [[0, 1, 5, 4, 3, 2], [0, 4, 5, 3, 2, 1], [0, 5, 3, 4, 2, 1], [0, 5, 4, 2, 3, 1], [0, 5, 4, 3, 1, 2], [0, 4, 3, 2, 1, 5]],
   [[0, 2, 1, 3, 5, 4], [0, 2, 4, 3, 5, 1], [0, 5, 1, 3, 2, 4]],
   [[0, 2, 1, 5, 4, 3], [0, 3, 5, 4, 2, 1], [0, 5, 2, 4, 3, 1], [0, 5, 4, 1, 3, 2], [0, 4, 3, 2, 5, 1], [0, 5, 3, 2, 1, 4]],
   [[0, 2, 4, 1, 5, 3], [0, 3, 5, 1, 4, 2], [0, 4, 1, 3, 5, 2], [0, 4, 2, 5, 1, 3], [0, 3, 1, 5, 2, 4], [0, 2, 5, 3, 1, 4]],
   [[0, 2, 5, 1, 4, 3], [0, 3, 5, 2, 4, 1], [0, 5, 2, 4, 1, 3], [0, 3, 2, 5, 1, 4], [0, 2, 5, 4, 1, 3], [0, 3, 5, 2, 1, 4]],
   [[0, 2, 5, 4, 3, 1], [0, 5, 1, 4, 3, 2], [0, 4, 3, 5, 2, 1], [0, 5, 3, 2, 4, 1], [0, 5, 4, 2, 1, 3], [0, 3, 2, 1, 5, 4]],
   [[0, 3, 1, 5, 4, 2], [0, 4, 1, 5, 3, 2], [0, 4, 2, 5, 3, 1], [0, 5, 3, 1, 4, 2], [0, 4, 3, 1, 5, 2], [0, 4, 2, 1, 5, 3]],
   [[0, 3, 2, 5, 4, 1], [0, 5, 2, 1, 4, 3]],
   [[0, 5, 4, 3, 2, 1]]]

/-- Verify every cyclic successor including the final return. -/
def cyclicValid (l:List (List ℕ)):Bool :=
  match l with
  | [] => false
  | x::xs => (l.zip (xs++[x])).all (fun (a,b)=>step a==b)

def returnPhase (l:List (List ℕ)):ℕ := ((l.map phase).sum)%6
def admissible (l:List (List ℕ)):Bool := returnPhase l==l.length%6
def goodBlocks : List (List (List ℕ)) := blocks.filter admissible

theorem words_length:words.length=120:=by
  rw [words,List.length_map,List.length_permutations,List.length_range']
  decide
theorem words_nodup :words.Nodup:=by
  unfold words
  apply List.Nodup.map
  · intro a b h; exact List.cons.inj h |>.2
  · exact List.nodup_permutations _ (List.nodup_range' 1)
theorem blocks_flatten_nodup:blocks.flatten.Nodup:=by decide
theorem blocks_rows_valid:blocks.flatten.all
    (fun w=>w.head?==some 0 && decide (w.tail.Perm (List.range' 1 5)))=true:=by decide

theorem blocks_subset_words:blocks.flatten⊆words:=by
  intro w hw
  have H:=List.all_eq_true.mp blocks_rows_valid w hw
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
  cases w with
  | nil => simp at H
  | cons a t =>
    have ha:a=0:=Option.some.inj H.1
    subst a
    apply List.mem_map.mpr
    exact ⟨t,List.mem_permutations.mpr H.2,rfl⟩

theorem blocks_partition : blocks.flatten.Perm words:=by
  apply (List.subperm_of_subset blocks_flatten_nodup blocks_subset_words).perm_of_length_le
  rw [words_length]
  decide
theorem blocks_cycles:blocks.all cyclicValid=true:=by decide
theorem blocks_length:blocks.length=24:=by decide
theorem goodBlocks_length:goodBlocks.length=22:=by decide
theorem good_length_one:(goodBlocks.filter (fun b=>b.length==1)).length=1:=by decide
theorem good_length_two:(goodBlocks.filter (fun b=>b.length==2)).length=1:=by decide
theorem good_length_three:(goodBlocks.filter (fun b=>b.length==3)).length=2:=by decide
theorem good_length_six:(goodBlocks.filter (fun b=>b.length==6)).length=18:=by decide
theorem good_lost_two:(goodBlocks.filter (fun b=>decide (2∣6/b.length))).length=3:=by decide
theorem good_lost_three:(goodBlocks.filter (fun b=>decide (3∣6/b.length))).length=2:=by decide

end DotLie39.SmithFaithfulSix
