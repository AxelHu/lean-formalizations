module

public import CommutingLifts.LieVerticesYoungPolarization
public import CommutingLifts.LieVerticesWordActual

/-!
# Young subgroups and their marked-word orbits
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D K : Type} [Field K] {n : ℕ}

def subgroup (f : Letter n → D) : Subgroup (Sn n) where
  carrier := {g | ∀ a, f (g a) = f a}
  one_mem' _ := rfl
  mul_mem' hg hh a := (hg _).trans (hh a)
  inv_mem' {g} hg a := (hg (g⁻¹ a)).symm.trans (congrArg f (g.apply_symm_apply a))

theorem mem_subgroup {f : Letter n → D} {g : Sn n} :
    g ∈ subgroup f ↔ ∀ a, f (g a) = f a := Iff.rfl

def content (f : Letter n → D) : Multiset D := (standard n).map f

theorem content_card (f : Letter n → D) : (content f).card = n := by
  rw [content,Multiset.coe_card,List.length_map,standard,length_initial]

theorem color_orbit (f : Letter n → D) {u v : List (Letter n)}
    (hu : u.Perm (standard n)) (hv : v.Perm (standard n)) (h : u.map f = v.map f) :
    ∃ g ∈ subgroup f, u.map g = v := by
  obtain ⟨p,rfl⟩ := realize hu
  obtain ⟨q,rfl⟩ := realize hv
  let g := q * p⁻¹
  have he : ((standard n).map p).map g = (standard n).map q := by
    rw [List.map_map]
    exact List.map_inj_left.mpr fun a _ => by simp [g]
  refine ⟨g,?_,he⟩
  rw [← he,List.map_map (f := g)] at h
  intro a
  exact (List.map_inj_left.mp h a ((list_perm p).mem_iff.mpr (complete a))).symm

theorem perm_rename {u : List (Letter n)} (hu : u.Perm (standard n)) (g : Sn n) :
    (u.map g).Perm (standard n) := (hu.map g).trans (list_perm g)

theorem subst_mem {z : W K (Letter n)} (hz : z ∈ rearrangements K (standard n))
    (g : Sn n) : Word.subst g z ∈ rearrangements K (standard n) := by
  induction hz using span_induction with
  | mem _ h =>
    obtain ⟨u,hu,rfl⟩ := h
    rw [subst_word]
    exact order_mem (mono_mem _) (perm_rename hu g)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

theorem polarize_fixed {f : Letter n → D} {g : Sn n} (hg : g ∈ subgroup f) (t : W K D) :
    Word.subst g (polarize f (standard n) t) = polarize f (standard n) t := by
  apply ext_degree (subst_mem (polarize_mem f _ t) g) (polarize_mem f _ t)
  intro u hu
  have hp : (u.map g.symm).map g = u := by simp
  rw [polarize_at f hu,← hp,sub_at g.injective,polarize_at f (perm_rename hu g.symm)]
  rw [hp,List.map_map]
  exact congrArg (fun v => atWord v t)
    (List.map_inj_left.mpr (fun a _ => mem_subgroup.mp ((subgroup f).inv_mem hg) a))

theorem fixed_coeffs {f : Letter n → D} {z : W K (Letter n)}
    (h : ∀ g ∈ subgroup f, Word.subst g z = z) {u v : List (Letter n)}
    (hu : u.Perm (standard n)) (hv : v.Perm (standard n)) (he : u.map f = v.map f) :
    atWord u z = atWord v z := by
  obtain ⟨g,hg,rfl⟩ := color_orbit f hu hv he
  simpa only [h g hg] using (sub_at g.injective u z).symm

end
end CommutingLifts.LieVertices.Young
