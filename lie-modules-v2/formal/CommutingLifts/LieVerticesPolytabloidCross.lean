module

public import CommutingLifts.LieVerticesPolytabloidTableau

/-!
# A collision-free crossing has the original box set
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- Cross the original rows with the column labels pulled back along `g`. -/
def cross (g : Sn n) (x : Letter n) : Fin t.rows × ℕ := (t.row x, t.col (g x))

def boxesSet := univ.image t.cell

theorem mem_boxesSet (p : Fin t.rows × ℕ) : p ∈ t.boxesSet ↔ p.2 < t.width p.1 := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact (t.boxes x).2.isLt
  · intro h
    refine mem_image.mpr ⟨t.boxes.symm ⟨p.1, p.2, h⟩, mem_univ _, ?_⟩
    unfold cell row col
    rw [t.boxes.apply_symm_apply]

/-- This sum of a row weight and a column weight is strictly positive on
the diagram and strictly negative everywhere else. -/
def potential (p : Fin t.rows × ℕ) : ℤ :=
  2 * (t.width p.1 : ℤ) - (2 * (p.2 : ℤ) + 1)

theorem potential_sum (g : Sn n) (hg : Function.Injective (t.cross g)) :
    ∑ p ∈ univ.image (t.cross g), t.potential p = ∑ p ∈ t.boxesSet, t.potential p := by
  rw [boxesSet, sum_image hg.injOn, sum_image t.cell_injective.injOn]
  simp only [potential, cross, cell, sum_sub_distrib]
  rw [Equiv.sum_comp g (fun x => 2 * (t.col x : ℤ) + 1)]

/-- Conservation of the total potential rules out any cell outside the diagram. -/
theorem cross_mem (g : Sn n) (hg : Function.Injective (t.cross g)) (x : Letter n) :
    t.cross g x ∈ t.boxesSet := by
  let A := t.boxesSet
  let B := univ.image (t.cross g)
  by_contra h
  have bad : (B \ A).Nonempty :=
    ⟨t.cross g x, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), h⟩⟩
  have hneg : ∑ p ∈ B \ A, t.potential p < 0 := by
    refine sum_neg (fun p hp => ?_) bad
    have hp' := mt (t.mem_boxesSet p).mpr (mem_sdiff.mp hp).2
    unfold potential
    omega
  have hpos : 0 ≤ ∑ p ∈ A \ B, t.potential p := by
    refine sum_nonneg (fun p hp => ?_)
    have hp' := (t.mem_boxesSet p).mp (mem_sdiff.mp hp).1
    unfold potential
    omega
  have heq : ∑ p ∈ B, t.potential p = ∑ p ∈ A, t.potential p := t.potential_sum g hg
  rw [← sum_inter_add_sum_sdiff B A, ← sum_inter_add_sum_sdiff A B, inter_comm B A] at heq
  omega

theorem factor (g : Sn n) (hg : Function.Injective (t.cross g)) :
    ∃ c : t.colGroup, ∃ r : t.rowGroup, g = c.val * r.val := by
  have h : ∀ x, ∃ y, t.cell y = t.cross g x := by
    intro x
    obtain ⟨y, _, hy⟩ := mem_image.mp (t.cross_mem g hg x)
    exact ⟨y, hy⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    exact hg ((hf x).symm.trans ((congrArg t.cell he).trans (hf y)))
  let r : Sn n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hr : r ∈ t.rowGroup := fun x => congrArg Prod.fst (hf x)
  have hc : g * r⁻¹ ∈ t.colGroup := by
    intro y
    obtain ⟨x, rfl⟩ := r.surjective y
    rw [Equiv.Perm.mul_apply, show r⁻¹ (r x) = x from r.symm_apply_apply x]
    exact (congrArg Prod.snd (hf x)).symm
  exact ⟨⟨_, hc⟩, ⟨r, hr⟩, (inv_mul_cancel_right _ _).symm⟩

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
