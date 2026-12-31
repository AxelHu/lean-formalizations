module
public import CommutingLifts.LieVerticesRelativeBuildingHomology

/-!
# Insertion at a comparable vertex of a strict chain
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A : Type} [PartialOrder P] [AddCommGroup A] {S T W : Set P}
    {x y z : P} {a b : List P} {n : ℕ} {f g : List P → A}


def flag (S : Set P) (a : List P) := a.Pairwise (· < ·) ∧ ∀ z ∈ a, z ∈ S

theorem ordered_flag (S : Set P) : Ordered (flag S) where
  strict := fun _ h => h.1
  closed := fun _ _ hs hb => ⟨hb.1.sublist hs,fun x hx => hb.2 x (hs.subset hx)⟩

theorem flag_cons :
    flag S (x::a) ↔ x ∈ S ∧ (∀ z ∈ a, x < z) ∧ flag S a := by
  simp only [flag,List.pairwise_cons,List.forall_mem_cons]
  tauto

theorem flag.comparable (ha : flag S a) (hx : x ∈ a) (hz : z ∈ a) : x ≤ z ∨ z ≤ x := by
  induction a with
  | nil => contradiction
  | cons y a ih =>
    obtain ⟨_,ht,ha⟩ := flag_cons.mp ha
    rcases List.mem_cons.mp hx with he|hx' <;> rcases List.mem_cons.mp hz with he'|hz'
    · exact Or.inl (he.trans he'.symm).le
    · rw [he]; exact Or.inl (ht _ hz').le
    · rw [he']; exact Or.inr (ht _ hx').le
    · exact ih ha hx' hz'

theorem flag.extend (hy : y ∈ S) (ha : flag S a) (hn : y ∉ a)
    (hc : ∀ z ∈ a, z ≤ y ∨ y ≤ z) :
    ∃ i, i ≤ a.length ∧ flag S (a.take i ++ y :: a.drop i) := by
  induction a with
  | nil => exact ⟨0,le_rfl,by simp [flag,hy]⟩
  | cons x a ih =>
    obtain ⟨hx,ht,ha⟩ := flag_cons.mp ha
    rw [List.mem_cons,not_or] at hn
    obtain ⟨hne,hn⟩ := hn
    rcases hc x (by simp) with hl|hl
    · obtain ⟨i,hi,hf⟩ := ih ha hn fun z hz => hc z (List.mem_cons_of_mem _ hz)
      refine ⟨i+1,Nat.succ_le_succ hi,flag_cons.mpr ⟨hx,?_,hf⟩⟩
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact ht _ (List.take_sublist _ _ |>.subset h)
      rcases List.mem_cons.mp h with rfl|h
      · exact hl.lt_of_ne (Ne.symm hne)
      exact ht _ (List.drop_sublist _ _ |>.subset h)
    · have hh := hl.lt_of_ne hne
      refine ⟨0,Nat.zero_le _,flag_cons.mpr ⟨hy,?_,flag_cons.mpr ⟨hx,ht,ha⟩⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hh
      exact hh.trans (ht _ hz)

omit [PartialOrder P] in
theorem insert_mem (a : List P) (x y : P) (i : ℕ) :
    x ∈ a.take i ++ y :: a.drop i ↔ x = y ∨ x ∈ a := by
  have h := List.mem_append (a := x) (s := a.take i) (t := a.drop i)
  rw [List.take_append_drop] at h
  rw [List.mem_append,List.mem_cons,h]
  tauto

omit [PartialOrder P] in
theorem insert_idx (hn : y ∉ a) (i : ℕ) (hi : i ≤ a.length) :
    (a.take i ++ y :: a.drop i).idxOf y = i := by
  have h : y ∉ a.take i := fun h => hn ((List.take_sublist _ _).subset h)
  rw [List.idxOf_append_of_notMem h,List.idxOf_cons_self,Nat.add_zero,
    List.length_take,min_eq_left hi]

theorem unique_insert (hn : y ∉ a) {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ a.length)
    (hs : flag S (a.take i ++ y :: a.drop i)) (ht : flag S (a.take j ++ y :: a.drop j)) :
    i = j := by
  have he := hs.1.eq_of_mem_iff ht.1 (fun z => by rw [insert_mem,insert_mem])
  exact (insert_idx hn i hi).symm.trans ((congrArg (fun s => s.idxOf y) he).trans (insert_idx hn j hj))

end Simplicial

end
end CommutingLifts.LieVertices.Relative
