module
public import CommutingLifts.LieVerticesWordSupport

/-!
# A coefficient which reads a rooted comb and a triangular minor for two roots
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [CommRing K]


theorem miss {s t z : List A} {a : A} {u v : W K A} (hu : u ∈ rearrangements K s)
    (hv : v ∈ rearrangements K t) (hn : s ≠ []) (ha : a ∉ s) :
    atWord (a :: z) (u*v) = 0 := by
  by_contra hc
  obtain ⟨x,y,e,p,_,_⟩ := product_support hu hv hc
  rcases List.cons_eq_append_iff.mp e with ⟨rfl,_⟩|⟨w,rfl,_⟩
  · exact hn p.symm.eq_nil
  exact ha (p.mem_iff.mp (List.mem_cons_self ..))

theorem comb_first (a : A) (x z : List A) (ha : a ∉ x) :
    atWord (a :: z) (comb K (a :: x)) = if x = z then 1 else 0 := by
  induction x using List.reverseRecOn generalizing z with
  | nil =>
    change atWord (a :: z) (letterWord K [a]) = _
    simp
  | append_singleton x b ih =>
    have hax : a ∉ x := fun h => ha (List.mem_append_left _ h)
    have hab : a ∉ [b] := fun h => ha (List.mem_append_right _ h)
    by_cases hl : (x ++ [b]).length = z.length
    · have hz : z ≠ [] := by intro h; rw [h] at hl; simp at hl
      have hx : (a :: z.dropLast).length = (a :: x).length := by
        simp at hl
        simp [List.length_dropLast, ← hl]
      have hsplit := List.dropLast_append_getLast hz
      rw [show a :: (x ++ [b]) = (a :: x) ++ [b] from rfl, comb_concat (by simp),
        bracket, map_sub, miss (mono_mem _) (comb_mem _) (by simp) hab, sub_zero]
      have eq : a :: z = (a :: z.dropLast) ++ [z.getLast hz] :=
        congrArg (List.cons a) hsplit.symm
      have e : x ++ [b] = z ↔ x = z.dropLast ∧ [b] = [z.getLast hz] := by
        constructor
        · intro h
          exact List.append_inj (h.trans hsplit.symm) (by simpa using hx.symm)
        · rintro ⟨h,g⟩; rw [h,g,hsplit]
      rw [eq,cut (comb_mem _) (mono_mem _) _ _ hx,ih _ hax,at_word]
      simp only [e]
      by_cases h : x = z.dropLast <;> by_cases g : b = z.getLast hz <;>
        simp [h,g]
    · rw [ite_eq_right (show x ++ [b] ≠ z from fun h => hl (congrArg List.length h))]
      by_contra he
      exact hl (by simpa using (perm_of_at (comb_mem _) he).length_eq.symm)

theorem pivot {a b : A} {x y u v : List A} (hd : ((a :: x) ++ (b :: y)).Nodup)
    (hl : u.length ≤ x.length) :
    atWord ((a :: u) ++ b :: v) (fork K a b x y) =
      if x = u ∧ y = v then 1 else 0 := by
  obtain ⟨h1,h2,h3⟩ := List.nodup_append.mp hd
  have h4 : a ∉ b :: y := fun h => h3 a (by simp) a h rfl
  have h5 : b ∉ a :: x := fun h => h3 b h b (by simp) rfl
  have h0 : atWord ((a :: u) ++ b :: v) (comb K (b :: y) * comb K (a :: x)) = 0 :=
    miss (z := u ++ b :: v) (comb_mem _) (comb_mem _) (by simp) h4
  rw [fork, bracket, map_sub, h0, sub_zero]
  rcases hl.eq_or_lt with he|lt
  · rw [cut (comb_mem _) (comb_mem _) _ _ (by simp [he]),
      comb_first a x u h1.notMem, comb_first b y v h2.notMem]
    by_cases h : x = u <;> simp [h]
  · rw [ite_eq_right (fun h => lt.ne (congrArg List.length h.1.symm))]
    by_contra hc
    obtain ⟨l,r,hr,p,_,_⟩ := product_support (comb_mem _) (comb_mem _) hc
    have hl := p.length_eq
    rw [List.length_cons] at hl
    rcases List.append_eq_append_iff.mp hr with ⟨w,e,f⟩|⟨w,e,_⟩
    · cases w with
      | nil => simp at e; rw [e,List.length_cons] at hl; omega
      | cons c w =>
        have hbc := (List.cons.inj f).1
        apply h5
        apply p.mem_iff.mp
        rw [e,hbc]
        exact List.mem_append_right _ (List.mem_cons_self ..)
    · have he := congrArg List.length e
      rw [List.length_cons,List.length_append] at he
      omega

end Word

end LieVertices

end
end CommutingLifts
