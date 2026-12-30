import MinimalAffine

/-!
Two separate information constraints for an augmented flag.
In an incomplete linear configuration use the direction bounds
with one freely variable merged rectangle. No separation of
coincident weights outside that rectangle is required.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
  (F : Family ι) (L : Finset ι)

def MergedTests : Prop :=
  ∀ P, F.Bad L P → ¬L ⊆ P → ¬P ⊆ L →
    cost F.w (P ∩ L) < F.info L → F.FilledBelow P →
    ∃ (g : ι → ℕ) (b : ℕ) (i j : ι),
      i ∈ P ∧ j ∈ P ∧ g i = b ∧ g j = b ∧ F.w i < F.w j ∧
      ∀ x : ℝ, 0 < x → ∀ t : ℝ, 0 < t →
        let θ := rate (P.filter fun a => g a = b) x t
        cost F.w (slow P F.w θ) ≤ F.info P →
        F.info P ≤ cost F.w (reached P F.w θ) →
        Bounds P g F.w θ (F.info P)

theorem augmented (remove : F.Removable) (al : F.admissible L)
    (lin : F.LinearLaw L) (angle : F.AngleInput L Ω)
    (test : F.MergedTests L) {D : Finset ι} (ad : F.admissible D) :
    F.info D = min (F.info F.roots)
      (cost F.w (D \ L) + min (F.info L) (cost F.w (D ∩ L))) := by
  rw [← F.cap_form L D]
  apply le_antisymm (F.upper_cap L al ad)
  by_contra! fail
  obtain ⟨P,hp,miss,cheap,filled⟩ := F.minimal_augmented L remove al lin angle ad fail
  have loss := (lt_min_iff.mp hp.2.2).2
  have fee : F.info P < cost F.w P := loss.trans_le (min_le_left _ _)
  have mixed : ¬P ⊆ L := by
    intro pl
    have eq := (lin P (F.closed_adm hp.1)).2
    rw [min_eq_right cheap.le,inter_eq_left.mpr pl] at eq
    exact fee.ne eq
  obtain ⟨g,b,i,j,ip,jp,ib,jb,ij,dirs⟩ := test P hp miss mixed cheap filled
  let R := P.filter fun a => g a = b
  have ir : i ∈ R := mem_filter.mpr ⟨ip,ib⟩
  have jr : j ∈ R := mem_filter.mpr ⟨jp,jb⟩
  have cls : ∀ a ∈ P, a ∈ R ↔ g a = b := by
    intro a ha
    simp [R,ha]
  apply fee.not_ge
  exact vary (filter_subset _ _) cls ir jr ij
    (fun a ha => F.positive a (F.within (F.closed_adm hp.1) ha))
    (F.nonzero hp.1 hp.2.1 ⟨i,ip⟩) dirs

/-- Once all the linear information is known, the remaining increment
is just the cost of the observed translations up to the residual cap. -/
theorem with_linear (remove : F.Removable) (al : F.admissible L)
    (lin : F.LinearLaw L) (angle : F.AngleInput L Ω)
    (test : F.MergedTests L) {D : Finset ι} (ad : F.admissible D) (sub : L ⊆ D) :
    F.info D - F.info L = min (F.info F.roots - F.info L) (cost F.w (D \ L)) := by
  rw [F.augmented L remove al lin angle test ad,inter_eq_right.mpr sub,
    min_eq_left (F.cap al),← min_sub_sub_right,add_sub_cancel_right]

end FlagRecovery.Price.Family
