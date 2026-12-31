module
public import CommutingLifts.LieVerticesColumns
public import CommutingLifts.LieVerticesWordPivot

/-!
# The predecessor determinant computes every coefficient of the staircase comb
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

open Equiv

variable [LinearOrder X]


open Matrix

variable (K : Type) [Field K]

open Word

omit [LinearOrder X] in
theorem miss_right (v p r : List X) (x : X) (hr : r ≠ []) (hx : x ∉ r) :
    atWord (p ++ r) (comb K v * letterWord K [x]) = 0 := by
  by_contra hc
  obtain ⟨a,b,h,_,hb,_⟩ := product_support (comb_mem _) (mono_mem _) hc
  have he : b = [x] := by simpa using hb
  subst b
  apply hx
  have h1 := congrArg (fun w : List X => w.getLast?) h
  simp [List.getLast?_eq_some_getLast hr] at h1
  rw [← h1]
  exact List.getLast_mem hr

omit [LinearOrder X] in
theorem miss_left (v l p : List X) (x : X) (hl : l ≠ []) (hx : x ∉ l) :
    atWord (l ++ p) (letterWord K [x] * comb K v) = 0 := by
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil hl
  change atWord ([b] ++ (w ++ p)) _ = _
  rw [Word.cut (mono_mem [x]) (comb_mem v) [b] _ rfl]
  have hn : x ≠ b := fun e => hx (e ▸ List.mem_cons_self ..)
  simp [hn]

variable [Fintype X]

theorem at_score (v w : List X) (hne : v ≠ []) (hs : v.Pairwise (· < ·))
    (hm : ∃ a ∈ v, ∀ b, a ≤ b) (hw : w.Perm v) :
    atWord w (comb K v) = score K w := by
  induction v using List.reverseRecOn generalizing w with
  | nil => contradiction
  | append_singleton v x ih =>
    by_cases hv : v = []
    · subst v
      simp at hw hm
      subst w
      change atWord [x] (letterWord K [x]) = _
      rw [singleton K x hm]
      simp
    obtain ⟨a,ha,hb⟩ := hm
    obtain ⟨hs',_,hq⟩ := List.pairwise_append.mp hs
    have small (b) (h : b ∈ v) := hq b h x (List.mem_singleton_self _)
    have ha' : a ∈ v := by
      rcases List.mem_append.mp ha with h|h
      · exact h
      obtain ⟨b,hb'⟩ := List.exists_mem_of_ne_nil v hv
      have e := List.mem_singleton.mp h
      exact False.elim ((small b hb').not_ge (e ▸ hb b))
    have hi (w : List X) := ih w hv hs' ⟨a,ha',hb⟩
    obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp (hw.mem_iff.mpr (by simp : x ∈ v ++ [x]))
    have hp : (p ++ r).Perm v :=
      (List.perm_middle.symm.trans (hw.trans List.perm_append_comm)).cons_inv
    have lt (b) (h : b ∈ p ++ r) := small b (hp.mem_iff.mp h)
    have hn : p ++ r ≠ [] := fun h => hv ((h ▸ hp.symm : v.Perm []).eq_nil)
    have hx : x ∉ p ++ r := fun h => (lt _ h).false
    rw [comb_concat hv,bracket,map_sub]
    by_cases h1 : r = []
    · subst r
      rw [List.append_nil] at hp hn hx
      simp only [List.append_nil] at lt
      rw [miss_left K v p [x] _ hn hx,sub_zero,Word.cut (comb_mem _) (mono_mem _) p [x] hp.length_eq,
        hi _ hp,push_right K x p lt hn,at_word,ite_eq_left rfl,mul_one]
    obtain ⟨b,s,rfl⟩ := List.exists_cons_of_ne_nil h1
    have hb' := lt b (by simp)
    rw [show p ++ x :: b :: s = (p ++ [x]) ++ b :: s by simp,miss_right K v (p ++ [x]) (b :: s) x h1 (fun h => hx (List.mem_append_right _ h)),List.append_assoc,List.singleton_append]
    by_cases h2 : p = []
    · subst p
      simp only [List.nil_append] at hp hx ⊢
      change 0 - atWord ([x] ++ (b :: s)) _ = _
      rw [Word.cut (mono_mem _) (comb_mem _) [x] (b :: s) rfl,
        hi _ hp,push_left K x b s hx hb',at_word,ite_eq_left rfl,one_mul,zero_sub]
    have hd := (List.nodup_append.mp (hp.nodup_iff.mpr hs'.nodup)).2.2
    rw [miss_left K v p _ _ h2 (fun h => hx (List.mem_append_left _ h)),
      inside K x b p s h2 (fun c h => lt c (List.mem_append_left _ h)) hb'
        (fun h => hd b h b (by simp) rfl),sub_zero]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
