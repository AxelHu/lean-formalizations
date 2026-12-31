module
public import CommutingLifts.LieVerticesRelativeHorizontal

/-!
# A mixed panel and the terminal panel
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

omit [Fintype P] in
theorem Cut.raise_change (h : Cut E H) (hx : Side E H x) (hz : ¬z ≤ H) (hzx : z ≤ x)
    (hb : ∀ w ∈ b, x ⊓ H ≤ w ∧ w ≤ H) : raiseBy z b = raiseBy x b := by
  apply List.map_congr_left
  intro w hw
  have ht := h.recover ⟨hzx.trans hx.1,hz⟩ hzx hx.1
  apply le_antisymm (sup_le_sup_right hzx _)
  refine sup_le ?_ le_sup_right
  exact ht.ge.trans (sup_le_sup_left (hb w hw).1 z)

omit [Fintype P] in
theorem Cut.mixed_term (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hx : Side E H x) (hb : ∀ w ∈ b, x ⊓ H ≤ w ∧ w ≤ H) (z : P) :
    f (a ++ z :: x :: raiseBy x b) =
      (if z = x ⊓ H then load E H Y f (a ++ [x ⊓ H]) x b else 0) +
      (if z ≤ x then load E H Y f a z ((x ⊓ H) :: b) else 0) := by
  by_cases hz : z ≤ H
  · have h₀ : load E H Y f a z ((x ⊓ H) :: b) = 0 := by
      by_contra hn
      exact (load_sound E H Y f hn).rise.1.2 hz
    rw [h₀,ite_self,add_zero]
    split
    next he =>
      subst z
      have ha' : Inside H (a ++ [x ⊓ H]) :=
        inside_append.mpr ⟨ha,inside_cons.mpr ⟨inf_le_right,by simp [Inside]⟩⟩
      rw [← h.read_splice hy hf ha' hx hb,splice,List.append_assoc]
      rfl
    next he =>
      by_contra hn
      have hs := (walk_cons.mp (walk_insert.mp (hf hn).walk).2.2).1
      exact he (h.intersect hx hz hs.le hs.dim_eq).symm
  · rw [ite_eq_right (show z ≠ x ⊓ H from fun he => hz (he.le.trans inf_le_right)),zero_add]
    split
    next hzx =>
      have hu : Side E H z := ⟨hzx.trans hx.1,hz⟩
      have ht : ∀ w ∈ (x ⊓ H) :: b, z ⊓ H ≤ w ∧ w ≤ H := by
        intro w hw
        have hv := inf_le_inf_right H hzx
        rcases List.mem_cons.mp hw with rfl|hm
        · exact ⟨hv,inf_le_right⟩
        exact ⟨hv.trans (hb _ hm).1,(hb _ hm).2⟩
      rw [← h.read_splice hy hf ha hu ht,splice]
      change _ = f (a ++ z :: (z ⊔ (x ⊓ H)) :: raiseBy z b)
      rw [h.recover hu hzx hx.1,h.raise_change hx hz hzx hb]
    next hzx =>
      by_contra hn
      exact hzx (walk_cons.mp (walk_insert.mp (hf hn).walk).2.2).1.le

theorem Cut.mixed_sum (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hx : Side E H x) (hb : ∀ w ∈ b, x ⊓ H ≤ w ∧ w ≤ H) :
    load E H Y f (a ++ [x ⊓ H]) x b +
      (∑ z : P, if z ≤ x then load E H Y f a z ((x ⊓ H) :: b) else 0) =
      ∑ z : P, f (a ++ z :: x :: raiseBy x b) := by
  simp_rw [h.mixed_term hy hf ha hx hb]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

theorem Cut.end_sum (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) : ∑ x : P, load E H Y f a x [] = ∑ x : P, f (a ++ [x]) := by
  apply sum_congr rfl
  intro x _
  by_cases hx : x ≤ H
  · have he : load E H Y f a x [] = 0 := by
      by_contra hn
      exact (load_sound E H Y f hn).rise.1.2 hx
    rw [he]
    by_contra hn
    exact (hf (Ne.symm hn)).escapes h hy (by rw [finish_snoc]; exact hx)
  · exact (h.read_actual hy hf ha hx (b := []) rfl).symm

end
end CommutingLifts.LieVertices.Relative
