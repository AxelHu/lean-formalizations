import AffinePrice

/-!
How to obtain the first recovered subspace from two exterior scales.
The direction bounds are tested only under the hypothetical closedness
of the column and only at a single common depth.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι : Type*} [DecidableEq ι]
namespace Family
variable (F : Family ι) (C : Finset ι)

def ColumnTests : Prop :=
  F.closed C → ∀ t : ℝ, 0 < t →
    cost F.w (slow C F.w (fun _ => t)) ≤ F.info C →
    F.info C ≤ cost F.w (reached C F.w (fun _ => t)) →
    Bounds C (fun _ => ()) F.w (fun _ => t) (F.info C)

/-- An active linear index cannot remove an entry of a completely
visible first column. -/
def Outside : Prop :=
  ∀ J, F.closed J → C ⊆ J → ¬ F.ordinary J →
    ∃ i ∈ J, i ∉ C ∧ F.admissible (J.erase i) ∧
      F.info J = F.info (J.erase i) + F.w i

theorem column_open (ac : F.admissible C) (sp : 0 < F.info C)
    (different : ∃ a ∈ C, ∃ z ∈ C, F.w a < F.w z)
    (tests : F.ColumnTests C) (loss : F.info C < cost F.w C) :
    ¬ F.closed C := by
  intro cl
  obtain ⟨a, ha, z, hz, az⟩ := different
  have pos : ∀ i ∈ C, 0 < F.w i := fun i hi => F.positive i (F.within ac hi)
  have cls : ∀ i ∈ C, i ∈ C ↔ (fun _ : ι => ()) i = () := by
    intro i hi
    simp [hi]
  obtain ⟨t, tp, lo, hi⟩ := normalize C (P := C) ⟨a, ha⟩ pos sp loss
    (x := 1) one_pos
  have ident : rate C 1 t = (fun _ => t) := by funext i; simp [rate]
  have dirs : Bounds C (fun _ => ()) F.w (rate C 1 t) (F.info C) := by
    rw [ident] at lo hi ⊢
    exact tests cl t tp lo hi
  have outside : ∀ i ∈ C, ∀ j ∈ C \ C, (1:ℝ) ≠ F.w i / F.w j := by simp
  rcases rigid_block (Subset.refl C) cls ha hz az pos one_pos tp outside lo hi dirs with
    ⟨_, full⟩ | ⟨_, empty⟩
  · have sub : slow C F.w (rate C 1 t) ⊆ C := filter_subset _ _
    rw [union_eq_left.mpr sub] at full
    exact (not_le.mpr loss) full
  · have sub : reached C F.w (rate C 1 t) ⊆ C := filter_subset _ _
    rw [sdiff_eq_empty_iff_subset.mpr sub] at empty
    simp [cost, not_le.mpr sp] at empty

/-- Under a strict deficit the column determines a nonempty ordinary
subflag. No deficit condition on the subflag itself is used. -/
theorem first_cut (ac : F.admissible C) (sp : 0 < F.info C)
    (different : ∃ a ∈ C, ∃ z ∈ C, F.w a < F.w z)
    (tests : F.ColumnTests C) (outside : F.Outside C)
    (loss : F.info C < cost F.w C) :
    ∃ J, C ⊂ J ∧ F.closed J ∧ F.ordinary J ∧ F.info J = F.info C := by
  obtain ⟨J, jc, cj, eq⟩ := F.extend ac
  have ne := F.column_open C ac sp different tests loss
  refine ⟨J, ⟨cj, fun jc' => ne ((Subset.antisymm jc' cj) ▸ jc)⟩, jc, ?_, eq⟩
  by_contra h
  obtain ⟨i, ij, ic, adm, gain⟩ := outside J jc cj h
  have sub : C ⊆ J.erase i := by
    intro a ha
    exact mem_erase.mpr ⟨fun ai => ic (ai ▸ ha), cj ha⟩
  have pos := F.positive i (F.within (F.closed_adm jc) ij)
  linarith only [F.mono ac adm sub, pos, gain, eq]

end Family
end FlagRecovery.Price
