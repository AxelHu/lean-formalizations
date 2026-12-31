module
public import CommutingLifts.LieVerticesRelativeCorrection

/-!
# A direct filling theorem for every truncated top cycle
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Translations


theorem ShortCycle.fill (hy : Y ≤ E) (hf : ShortCycle E Y f) :
    ∃ g, Interior E Y g ∧ lastFace g = f := by
  generalize hd : dim E - dim Y = d
  induction d generalizing E f with
  | zero =>
    refine ⟨0,⟨fun _ hn => (hn rfl).elim,fun _ _ _ => by simp⟩,?_⟩
    funext a
    have hz : f a = 0 := by
      by_contra hn
      have := (hf.support hn).length
      omega
    simp [hz,lastFace]
  | succ d ih =>
    obtain ⟨H,h,hY⟩ := cut_above (lt_of_le_of_ne hy (by rintro rfl; omega))
    have hd' : dim H - dim Y = d := by have := h.gap; omega
    have lift (x : P) : ∃ g, Interior H Y g ∧ lastFace g = shortRead E H f x ∧
        (¬Point E H x → g = 0) := by
      by_cases hx : Point E H x
      · obtain ⟨g,hg,he⟩ := ih hY (h.short_lower hY hf x) hd'
        exact ⟨g,hg,he,fun hn => (hn hx).elim⟩
      · exact ⟨0,⟨fun _ hn => (hn rfl).elim,fun _ _ _ => by simp⟩,
          funext fun a => by simp [lastFace,shortRead,hx],fun _ => rfl⟩
    choose w hw he hz using lift
    have hr : OpenRows E H Y w :=
      ⟨fun {x s} hn => ⟨Classical.byContradiction (fun h => hn (congrFun (hz x h) s)),
        (hw x).support hn⟩,hw⟩
    let v := extend E H Y w
    have hv : Interior E Y v := h.open_extension hY hr
    have ht : VanishFront E H (f - lastFace v) := by
      intro x a hx ha
      rw [Pi.sub_apply,sub_eq_zero]
      rw [show v = extend E H Y w from rfl,h.short_raise hY hr hx ha,he x,
        shortRead,ite_eq_left ⟨hx,ha⟩]
    obtain ⟨u,hu,hu'⟩ := h.fill_residual hY (hf.sub hv.last) ht
    refine ⟨u+v,⟨?_,?_⟩,?_⟩
    · intro a hn
      by_cases ha : u a = 0
      · exact hv.support (fun he' => hn (by simp [ha,he']))
      · exact hu.support ha
    · intro a x b
      simp only [Pi.add_apply,sum_add_distrib,hu.panel,hv.panel,add_zero]
    · have ha : lastFace (u+v) = lastFace u + lastFace v :=
        funext fun a => by simp only [lastFace,Pi.add_apply,sum_add_distrib]
      rw [ha,hu',sub_add_cancel]

theorem terminal_surjective (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (hy : Y ≤ E) : Function.Surjective (terminal R A E Y) := by
  intro f
  obtain ⟨g,hg,he⟩ := ShortCycle.fill hy (show ShortCycle E Y f.val from f.property)
  exact ⟨⟨g,hg⟩,Subtype.ext he⟩

end
end CommutingLifts.LieVertices.Relative
