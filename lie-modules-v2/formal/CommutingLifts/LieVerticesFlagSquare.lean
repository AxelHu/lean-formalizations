module
public import CommutingLifts.LieVerticesFlagCore

/-!
# The signed relative flag differential squares to zero
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

variable (K : Type) [Field K] {x y z : Chain l r}

theorem reverse_mid {i j : D}
    (hi' : insert i x.val = y.val)
    (hj : j ∉ y.val) (hj' : insert j y.val = z.val) :
    ∃ t : Chain l r, y ≠ t ∧ insert j x.val = t.val ∧ insert i t.val = z.val := by
  have hz : insert i (insert j x.val) = z.val := by rw [insert_comm,hi',hj']
  have ht : insert j x.val ⊆ z.val := hz ▸ subset_insert _ _
  let t : Chain l r := ⟨_,between x z (subset_insert j x.val) ht⟩
  refine ⟨t,?_,rfl,hz⟩
  intro h
  exact hj (h.symm ▸ (show j ∈ t.val from mem_insert_self _ _))

theorem two_paths {i j : D} {t : Chain l r}
    (hi' : insert i x.val = y.val)
    (hj' : insert j y.val = z.val)
    (ht : insert j x.val = t.val)
    (v : Chain l r) (hx : Adds x.val v.val) (hz : Adds v.val z.val) :
    v = y ∨ v = t := by
  obtain ⟨k,hk,hk'⟩ := hx
  have h : k ∈ z.val := hz.sub (hk' ▸ mem_insert_self _ _)
  rw [← hj',← hi'] at h
  rcases mem_insert.mp h with rfl|h
  · exact Or.inr (Subtype.ext (hk'.symm.trans ht))
  · cases (mem_insert.mp h).resolve_right hk
    exact Or.inl (Subtype.ext (hk'.symm.trans hi'))

theorem cancel_paths {i j : D} {t : Chain l r}
    (hi : i ∉ x.val) (hi' : insert i x.val = y.val)
    (hj : j ∉ y.val) (hj' : insert j y.val = z.val)
    (ht : insert j x.val = t.val) (ht' : insert i t.val = z.val) :
    incidence K z.val y.val * incidence K y.val x.val +
      incidence K z.val t.val * incidence K t.val x.val = 0 := by
  have hn : j ≠ i := by intro h; exact hj (h.symm ▸ (hi' ▸ mem_insert_self _ _))
  have hjx : j ∉ x.val := fun h => hj (hi' ▸ mem_insert_of_mem h)
  have hit : i ∉ t.val := by simp [← ht,hn.symm,hi]
  have hjz : j ∈ z.val := hj' ▸ mem_insert_self _ _
  have hiz : i ∈ z.val := ht' ▸ mem_insert_self _ _
  rw [incidence_at K hj hj',incidence_at K hi hi',
    incidence_at K hit ht',incidence_at K hjx ht,← hi',← ht]
  rcases comparable z hiz hjz hn.symm with h|h
  · rw [position_before hi h,position_after h.not_gt,pow_succ]
    ring
  · rw [position_before hjx h,position_after h.not_gt,pow_succ]
    ring

theorem square [Fintype D] (l r : D) :
    coboundary K l r * coboundary K l r = 0 := by
  ext z x
  rw [Matrix.mul_apply,Matrix.zero_apply]
  let f := fun v : Chain l r => incidence K z.val v.val * incidence K v.val x.val
  change ∑ v, f v = 0
  by_cases h : ∃ v, f v ≠ 0
  · obtain ⟨y,hy⟩ := h
    obtain ⟨i,hi,hi'⟩ := (incidence_ne K).mp (right_ne_zero_of_mul hy)
    obtain ⟨j,hj,hj'⟩ := (incidence_ne K).mp (left_ne_zero_of_mul hy)
    obtain ⟨t,ht,he,hf⟩ := reverse_mid (x := x) (y := y) (z := z) hi' hj hj'
    rw [← sum_subset (subset_univ ({y,t} : Finset _)) (by
      intro v _ hv
      by_contra h'
      have hh := two_paths (x := x) (y := y) (z := z) (t := t) hi' hj' he v
        ((incidence_ne K).mp (right_ne_zero_of_mul (show f v ≠ 0 from h')))
        ((incidence_ne K).mp (left_ne_zero_of_mul (show f v ≠ 0 from h')))
      exact hv (by simpa only [mem_insert,mem_singleton] using hh))]
    rw [sum_pair ht]
    exact cancel_paths K (x := x) (y := y) (z := z) (t := t) hi hi' hj hj' he hf
  · exact sum_eq_zero fun v _ => not_ne_iff.mp (not_exists.mp h v)

end Flags

end LieVertices

end
end CommutingLifts
