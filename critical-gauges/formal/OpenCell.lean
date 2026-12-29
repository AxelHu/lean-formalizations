import FlagCell

/-! Bounded cells are open in the pair (frame, representative). -/
noncomputable section
open Matrix Topology Filter Set
namespace Critical.Selected.Cuts
variable {d : ℕ} (K : Cuts d)

theorem mask_cont (k : ℕ) : Continuous (mask k : Mat d → Mat d) := by
  apply continuous_matrix
  intro i j
  simp only [mask,Matrix.of_apply]
  split_ifs <;> fun_prop

theorem inv_corner {W : Mat d} {k : ℕ} (ok : (mask k W).det ≠ 0) :
    ContinuousAt (fun A => (mask k A)⁻¹) W := by
  have h : ContinuousAt Ring.inverse (mask k W).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ok
  exact (continuousAt_matrix_inv _ h).comp (mask_cont k).continuousAt

theorem pivot_cont {W : Mat d} {k : ℕ} (ok : (mask k W).det ≠ 0) (i j : Fin d) :
    ContinuousAt (fun A => pivot k A j i) W := by
  have c : Continuous (fun z : Mat d × Mat d =>
      ∑ l : Fin d, if l.val < k then z.1 i l * z.2 l j else 0) := by
    apply continuous_finset_sum
    intro l _
    split_ifs <;> fun_prop
  exact c.continuousAt.comp (continuousAt_id.prodMk_nhds (inv_corner ok))

def cell (c : ℝ) : Set (Mat d) :=
  {W | K.good W ∧ ∀ i, ‖K.coords W i‖ < c}

theorem cell_open (c : ℝ) : IsOpen (K.cell c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro W ⟨g,z⟩
  have a : ∀ᶠ A in 𝓝 W, K.good A := by
    change ∀ᶠ A in 𝓝 W, ∀ k ∈ K.levels, (mask k A).det ≠ 0
    apply (eventually_all_finset K.levels).mpr
    exact fun k hk => ((mask_cont k).matrix_det.continuousAt).eventually_ne (g k hk)
  have b : ∀ᶠ A in 𝓝 W, ∀ i, ‖K.coords A i‖ < c := by
    apply eventually_all.mpr
    intro i
    have h := pivot_cont (g _ (K.chosen i.val.2).1) i.val.1 i.val.2
    exact h.norm.eventually (gt_mem_nhds (z i))
  exact a.and b

theorem cell_full (W : Mat d) (g : K.good W) :
    ∃ k : ℕ, W ∈ K.cell (k+1) := by
  obtain ⟨k,h⟩ := exists_nat_ge (∑ i, ‖K.coords W i‖)
  refine ⟨k,g,fun i => lt_of_le_of_lt ?_ (lt_add_one _)⟩
  exact (Finset.single_le_sum (f := fun i => ‖K.coords W i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans h

end Critical.Selected.Cuts
