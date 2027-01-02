module
public import PrefixChoice.Cover

/-!
# Two observations, with arbitrary row lengths

Contract an arbitrary first covector. The active leaves at the next
level satisfy a dimension inequality. Thus every linear conversion
on two levels gives an integral assignment of the first level.
-/

@[expose] public section
namespace PrefixChoice

open scoped Classical
open Finset Module Function
open CantorModuli.Tree

variable {S T : Forest} {K : Type*} [Field K]
variable {F : Maps S T K} {D : T.vertex 2 → S.vertex 2 → K}

noncomputable def sizes (S : Forest) (i : S.vertex 1) := (S.below i).card

def Bins (S T : Forest) := Packs univ univ (sizes S) (sizes T)

theorem count_sizes (a : Finset (S.vertex 1)) :
    (∑ i ∈ a, sizes S i) = (S.children a).card := by
  simpa [sizes] using (S.children_sum a (fun _ => 1)).symm

theorem support_bound (h : Converts 2 F D)
    (x : T.vertex 1 → K) :
    (∑ j with x j ≠ 0, sizes T j) ≤ ∑ i with F 0 i x ≠ 0, sizes S i := by
  rw [count_sizes,count_sizes]
  let a := S.children (univ.filter fun i => F 0 i x ≠ 0)
  let t := T.children (univ.filter fun j => x j ≠ 0)
  by_contra! hn
  have hl : (∑ _ ∈ a, (1:ℕ)) < ∑ _ ∈ t, (1:ℕ) := by simpa using hn
  obtain ⟨z,⟨v,hv⟩,hz⟩ := weighted_active a t (F 1) (fun _ => 1)
    (fun _ => 1) (by simp) hl
  have hzero : ∀ w ∈ a, F 1 w z = 0 := by
    intro w hw
    by_contra hne
    have h1 := card_pos.mpr (show (a.filter (fun u => F 1 u z ≠ 0)).Nonempty from
      ⟨w,mem_filter.mpr ⟨hw,hne⟩⟩)
    have eq : (a.filter (fun u => F 1 u z ≠ 0)).card = 0 := by simpa using hz
    omega
  have hp : x (T.parent 1 v) ≠ 0 ∧ z v ≠ 0 := by
    simpa [t,Forest.children] using hv
  let y : T.Covectors K := update (update 0 0 x) 1 z
  have hy : y 0 = x := by simp [y]
  have hy' : y 1 = z := by simp [y]
  have e := h y v
  have left : T.evaluate y 2 v ≠ 0 := by
    simpa [Forest.evaluate,hy,hy'] using mul_ne_zero hp.1 hp.2
  apply left
  rw [e]
  apply sum_eq_zero
  intro w _
  by_cases he : F 0 (S.parent 1 w) x = 0
  · simp [Forest.evaluate,pull,hy,he]
  have hw : w ∈ a := by simp [a,Forest.children,he]
  simp [Forest.evaluate,pull,hy',hzero w hw]

theorem to_bins (h : Converts 2 F D) (ht : T.Live 2) : Bins S T :=
  weighted_packing (F 0) (fun j => card_pos.mpr (ht 1 (by decide) j)) (support_bound h)

end PrefixChoice
