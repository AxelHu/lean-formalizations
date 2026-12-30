module
public import CommutingLifts.LieProportionsOrbit

/-!
# Lexicographic comparison, suffixes and Lyndon rotations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces

variable {α : Type} [LinearOrder α] {x y : List α}

theorem cancel (u : List α) : u ++ x < u ++ y ↔ x < y := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, List.cons_lt_cons_iff,
      lt_self_iff_false, true_and, false_or, ih]

/-- Equal prefix lengths allow arbitrary, and different, tails. -/
theorem compare_heads (h : x < y) (hl : x.length = y.length) (u v : List α) :
    x ++ u < y ++ v := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons, Nat.succ_inj] at hl
      rw [List.cons_lt_cons_iff] at h
      rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      exact h.imp_right (fun ⟨hab,hxy⟩ => ⟨hab,ih hxy hl⟩)

theorem cut_compare {z : List α} (h : x < y ++ z) :
    x < y ∨ ∃ t, x = y ++ t := by
  induction y generalizing x with
  | nil => exact Or.inr ⟨x,rfl⟩
  | cons b y ih =>
    cases x with
    | nil => exact Or.inl List.Lex.nil
    | cons a x =>
      rw [List.cons_append, List.cons_lt_cons_iff] at h
      rcases h with hab | ⟨rfl,ht⟩
      · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inl hab))
      rcases ih ht with hy | ⟨t,ht'⟩
      · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hy⟩))
      · exact Or.inr ⟨t,by rw [ht', List.cons_append]⟩

def SuffixMin (w : List α) : Prop :=
  ∀ u v, w = u ++ v → 0 < u.length → 0 < v.length → w < v

def RotMin (w : List α) : Prop :=
  ∀ u v, w = u ++ v → 0 < u.length → 0 < v.length → w < v ++ u

theorem suffix_rot (h : SuffixMin x) : RotMin x :=
  fun u v he hu hv => List.Lex.append_right _ u (h u v he hu hv)

theorem rot_suffix (h : RotMin x) : SuffixMin x := by
  intro u v he hu hv
  have h' := h u v he hu hv
  rcases cut_compare h' with hlt | ⟨t, ht⟩
  · exact hlt
  have len : t.length = u.length := by
    have hl := congrArg List.length (he.symm.trans ht)
    rw [List.length_append,List.length_append] at hl
    omega
  have htu : t < u := (cancel v).mp (ht.symm.trans_lt h')
  have h0 := h v t ht hv (by omega)
  exact False.elim (h0.not_ge ((compare_heads htu len v v).le.trans_eq he.symm))

theorem suffix_of_canon {n : ℕ} (c : Canon n) : SuffixMin (Series.string c.val) := by
  apply rot_suffix
  intro u v he hu hv
  have hl : u.length < (Series.string c.val).length := by rw [he, List.length_append]; omega
  have hr : (Series.string c.val).rotate u.length = v ++ u := by
    rw [he,List.rotate_append_length_eq]
  rw [← hr]
  exact lt_of_le_of_ne (c.property.2 _) (Ne.symm (primitive_free c.property.1 _ hu hl))

theorem split_suffix (h : SuffixMin x) (hlen : 1 < x.length) :
    ∃ u v, x = u ++ v ∧ 0 < u.length ∧ 0 < v.length ∧ SuffixMin u ∧ SuffixMin v := by
  obtain ⟨i, hi, hm⟩ := exists_min_image (Ico 1 x.length) (fun i => x.drop i)
    ⟨1, mem_Ico.mpr ⟨le_rfl, hlen⟩⟩
  obtain ⟨hi₀, hi₁⟩ := mem_Ico.mp hi
  let u := x.take i
  let v := x.drop i
  have he : x = u ++ v := (List.take_append_drop _ _).symm
  have hu : 0 < u.length := by unfold u; rw [List.length_take]; omega
  have hv : 0 < v.length := by unfold v; rw [List.length_drop]; omega
  have minimal (a b : List α) (he' : x = a ++ b) (ha : 0 < a.length)
      (hb : 0 < b.length) : v ≤ b := by
    have hle : a.length < x.length := by rw [he', List.length_append]; omega
    have h' := hm a.length (mem_Ico.mpr ⟨ha, hle⟩)
    change v ≤ x.drop a.length at h'
    rwa [he', List.drop_left] at h'
  refine ⟨u,v,he,hu,hv,?_,?_⟩
  · intro a b he' ha hb
    have hab : x = a ++ (b ++ v) := by rw [he, he', List.append_assoc]
    have hlt : u ++ v < b ++ v :=
      he.symm.trans_lt (h a _ hab ha (by rw [List.length_append]; omega))
    rcases cut_compare hlt with h' | ⟨z,hz⟩
    · have hp : ([] : List α) < v := by
        cases hv' : v with
        | nil => rw [hv'] at hv; contradiction
        | cons => exact List.Lex.nil
      have hh := (cancel u).mpr hp
      rw [List.append_nil] at hh
      exact hh.trans h'
    have hu' : b.length ≤ u.length := by rw [he', List.length_append]; omega
    have hget : u.take b.length = b := by
      have ht := congrArg (List.take b.length) hz
      rwa [List.take_append_of_le_length hu', List.take_append_of_le_length le_rfl,
        List.take_length] at ht
    let t := u.drop b.length
    have ht : u = b ++ t := by
      conv => lhs; rw [← List.take_append_drop b.length u, hget]
    have ht' : 0 < t.length := by
      unfold t
      rw [List.length_drop, he', List.length_append]
      omega
    have hmin := minimal b (t ++ v) (by rw [he, ht, List.append_assoc]) hb
      (by rw [List.length_append]; omega)
    rw [ht, List.append_assoc] at hlt
    exact False.elim (((cancel b).mp hlt).not_ge hmin)
  · intro a b he' ha hb
    have hmin := minimal (u ++ a) b (by rw [he, he', List.append_assoc])
      (by rw [List.length_append]; omega) hb
    exact lt_of_le_of_ne hmin (by
      intro eq
      have heq := congrArg List.length (eq.symm.trans he')
      rw [List.length_append] at heq
      omega)

end Necklaces

end LieProportions

end
end CommutingLifts
