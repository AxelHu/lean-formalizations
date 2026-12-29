import FlagCuts

/-! Explicit block elimination by inverting a single minor for each cut.
The column used at its first cut works at every subsequent cut. -/
noncomputable section
open Module Matrix
namespace Critical.Selected.Cuts
variable {d : ℕ} (K : Cuts d)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def initial (d k : ℕ) := {j : Fin d | j.val < k}

def mask (k : ℕ) (W : Mat d) : Mat d :=
  Matrix.of fun i j => if i.val < k ∧ j.val < k then W i j else if i = j then 1 else 0

def good (W : Mat d) := ∀ k ∈ K.levels, (mask k W).det ≠ 0

def pivot (k : ℕ) (W : Mat d) (j i : Fin d) :=
  ∑ l : Fin d, if l.val < k then W i l * (mask k W)⁻¹ l j else 0

def coords (W : Mat d) (r : K.roots) := pivot (K.next r.val.2) W r.val.2 r.val.1

theorem top {k : ℕ} {W : Mat d} (ne : (mask k W).det ≠ 0)
    (i j : Fin d) (hi : i.val < k) : pivot k W j i = if i = j then 1 else 0 := by
  have eq := congrArg (fun A : Mat d => A i j) (mul_nonsing_inv (mask k W) (isUnit_iff_ne_zero.mpr ne))
  simp only [Matrix.mul_apply,Matrix.one_apply] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l.val < k
  · simp [mask,hi,hl]
  · have neq : i ≠ l := fun h => hl (h ▸ hi)
    simp [mask,hi,hl,neq]

theorem entry {W : Mat d} (ok : K.good W) (j i : Fin d) :
    chartMatrix K.roots (K.coords W) i j = pivot (K.next j) W j i := by
  by_cases h : (i,j) ∈ K.roots
  · simp [chartMatrix,coords,h]
  · have hi : i.val < K.next j := by simpa [roots] using h
    rw [top (ok _ (K.chosen j).1) _ _ hi]
    simp [chartMatrix,h]

theorem pivot_inside {k : ℕ} (W : Mat d) (j : Fin d) {l : ℕ} (le : l ≤ k) :
    pivot l W j ∈ plane (initial d k) W := by
  have eq : pivot l W j =
      ∑ t : Fin d, if t.val < l then (mask l W)⁻¹ t j • (fun i => W i t)
        else (0 : Fin d → ℝ) := by
    ext i
    simp [pivot,Finset.sum_apply,ite_apply,smul_eq_mul,mul_comm]
  rw [eq]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs with h
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,h.trans_le le,rfl⟩)
  · exact Submodule.zero_mem _

theorem cell_planes {W : Mat d} (ok : K.good W) {k : ℕ} (hk : k ∈ K.levels) :
    plane (initial d k) (chartMatrix K.roots (K.coords W)) = plane (initial d k) W := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    simp_rw [K.entry ok]
    exact pivot_inside W j (K.first hk hj)
  · classical
    let S := initial d k
    let U := chartMatrix K.roots (K.coords W)
    have ind := Matrix.linearIndependent_cols_of_det_ne_zero
      (show U.det ≠ 0 by rw [K.unipotent]; norm_num)
    unfold plane
    rw [Set.image_eq_range,Set.image_eq_range]
    apply le_trans (b := Fintype.card S)
    · exact finrank_range_le_card _
    · exact (finrank_span_eq_card (ind.comp (fun i : S => i.val) Subtype.val_injective)).ge

end Critical.Selected.Cuts
