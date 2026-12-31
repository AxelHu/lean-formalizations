import Typical.Columns
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Replacing the last column of a leading minor -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical
open Matrix LocalTest.Masked.Atlas

section Initial

variable {I : Type*} [Fintype I] [LinearOrder I]
def level (i : I) := (Finset.univ.filter (· ≤ i)).card

def initial (i : I) : Grade I (level i) :=
  ⟨Finset.univ.filter (· ≤ i),powersetCard.mem_iff.mpr rfl⟩

theorem initial_mem (i k : I) : k ∈ initial i ↔ k ≤ i := by
  change k ∈ Finset.univ.filter (· ≤ i) ↔ _
  simp

def Upper (T : Square I) : Prop := ∀ i j, j < i → T i j = 0

theorem Upper.det {T : Square I} (h : Upper T) : T.det = ∏ i, T i i :=
  det_of_upperTriangular (by intro i j hij; exact h i j hij)

theorem Upper.preserve {T : Square I} (h : Upper T) (i : I) :
    Preserves (initial i) T := by
  intro k hk j hj
  exact h _ _ (((initial_mem _ _).mp hj).trans_lt (lt_of_not_ge (mt (initial_mem _ _).mpr hk)))

theorem upper_of_preserve {T : Square I} (h : ∀ i, Preserves (initial i) T) :
    Upper T := by
  intro i j hj
  exact h j i (mt (initial_mem _ _).mp hj.not_ge) j ((initial_mem j j).mpr le_rfl)

theorem Upper.nonzero {T : Basis I} (h : Upper T.val) (i : I) : T.val i i ≠ 0 := by
  have he := ((isUnit_iff_isUnit_det _).mp T.isUnit).ne_zero
  rw [h.det,Finset.prod_ne_zero_iff] at he
  exact he i (Finset.mem_univ _)

theorem principal {n : ℕ} {A : Square I} (s : Grade I n)
    (h : ∀ i ∈ s, ∀ j ∈ s, j < i → A i j = 0) :
    compound n A s s =
      ∏ i, A (powersetCard.ofFinEmbEquiv.symm s i) (powersetCard.ofFinEmbEquiv.symm s i) := by
  rw [coefficient,← det_transpose]
  let f := powersetCard.ofFinEmbEquiv.symm s
  have hm (k) : f k ∈ s :=
    (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k,rfl⟩
  apply det_of_upperTriangular
  intro i j h'
  exact h _ (hm i) _ (hm j) (f.strictMono h')

end Initial

section Replace

variable {I : Type*} [Fintype I] [LinearOrder I]
def lead (T : Square I) (i : I) : ℝ :=
  compound (level i) T (initial i) (initial i)

theorem Upper.lead_ne {T : Basis I} (h : Upper T.val) (i : I) :
    lead T.val i ≠ 0 := by
  rw [lead,principal _ (fun k _ l _ => h k l),Finset.prod_ne_zero_iff]
  exact fun k _ => h.nonzero _

/-- Replace the last column of a leading minor. Without division,
the two minors have exactly the same ratio as the two row entries. -/
theorem replace_last {T : Square I} (h : Upper T) (i j : I) :
    lead (T.updateCol i (T.col j)) i * T i i = lead T i * T i j := by
  let s := initial i
  let f := powersetCard.ofFinEmbEquiv.symm s
  have hg (k) (hk : k ∈ s) (l) (_ : l ∈ s) (hl : l < k) :
      T.updateCol i (T.col j) k l = 0 := by
    have hn : l ≠ i := (hl.trans_le ((initial_mem _ _).mp hk)).ne
    rw [updateCol_apply,if_neg hn]
    exact h _ _ hl
  obtain ⟨r,hr⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr
    ((initial_mem _ _).mpr le_rfl)
  let g := fun k => T.updateCol i (T.col j) (f k) (f k)
  let d := fun k => T (f k) (f k)
  have hh : ∏ k ∈ Finset.univ.erase r, g k = ∏ k ∈ Finset.univ.erase r, d k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hn : f k ≠ i := by
      intro e
      exact (Finset.mem_erase.mp hk).1 (f.injective (e.trans hr.symm))
    simp only [g,d,updateCol_apply,if_neg hn]
  have hg' : g r = T i j := by
    change f r = i at hr
    simp [g,hr,updateCol_apply]
  have hd : d r = T i i := by
    change f r = i at hr
    simp [d,hr]
  rw [lead,lead,principal s hg,principal s (fun k _ l _ => h k l)]
  change (∏ k, g k) * T i i = (∏ k, d k) * T i j
  rw [← Finset.prod_erase_mul _ g (Finset.mem_univ r),
    ← Finset.prod_erase_mul _ d (Finset.mem_univ r),hh,hg',hd]
  ring

end Replace

section Rows

variable {I : Type*} [Fintype I] [LinearOrder I]
/-- If the leading minor controls every minor of this order, then
the diagonal entry controls every entry of the corresponding row. -/
theorem row_bound {T : Basis I} {b : ℝ} (h : Upper T.val) (i : I)
    (he : Bound (compound (level i) T.val) (b * |lead T.val i|)) (j : I) :
    |T.val i j| ≤
      (Fintype.card (Grade I (level i)) * (b * (level i).factorial:ℝ)) * |T.val i i| := by
  let E := (1 : Square I).updateCol i (Pi.single j 1)
  have hE : Bound E 1 := by
    intro a k
    unfold E
    rw [updateCol_apply,Pi.single_apply,Matrix.one_apply]
    split_ifs <;> norm_num
  have ht : T.val * E = T.val.updateCol i (T.val.col j) := by
    unfold E
    rw [mul_updateCol,mul_one,mulVec_single_one]
  have hp := he.mul (hE.compound (level i))
  rw [← compound_mul,ht,one_pow,mul_one] at hp
  have hu := hp (initial i) (initial i)
  have hv := congrArg (fun x : ℝ => |x|) (replace_last h i j)
  simp only [abs_mul] at hv
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (h.lead_ne i))
  rw [← hv]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_eq (by ring)

/-- The correct comparison for a prefix is with the Plücker vector of
the independent tail, without a tailored orthonormal basis. -/
theorem wedge_value (P U V : Basis I) (i : I)
    (h : Upper (V⁻¹ * P * U : Basis I).val) :
    compound (level i) P.val *ᵥ plucker U (initial i) =
      lead (V⁻¹ * P * U : Basis I).val i • plucker V (initial i) := by
  let D := (V⁻¹ * P * U : Basis I).val
  have he : P.val * U.val = V.val * D := by
    unfold D
    rw [← Units.val_mul,← Units.val_mul,← mul_assoc,mul_inv_cancel_left]
  change (compound _ P.val * compound _ U.val).col _ = _
  rw [← compound_mul,he,compound_mul]
  change compound _ V.val *ᵥ (compound _ D).col (initial i) = _
  rw [(h.preserve i).line,mulVec_single]
  funext k
  exact mul_comm _ _

end Rows

section Ratio

variable {I : Type*} [Fintype I] [LinearOrder I]
def Witness (i : I) (b : ℝ) (P U : Basis I) : Prop :=
  ∀ a, ‖(compound (level i) P.val).row a‖ ≤
    b * |(compound (level i) P.val *ᵥ plucker U (initial i)) a|

theorem matrix_bound {P U V : Basis I} {b : ℝ} {i : I}
    (hb : 0 ≤ b) (hV : Bound V.val b) (hw : Witness i b P U)
    (h : Upper (V⁻¹ * P * U : Basis I).val) :
    Bound (compound (level i) P.val)
      (b * ((level i).factorial * b^(level i)) * |lead (V⁻¹*P*U : Basis I).val i|) := by
  intro a k
  have hr : |compound (level i) P.val a k| ≤ ‖(compound (level i) P.val).row a‖ :=
    norm_le_pi_norm ((compound (level i) P.val).row a) k
  refine (hr.trans (hw a)).trans ?_
  rw [wedge_value P U V i h,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hV.compound (level i) a (initial i)) (abs_nonneg _)) hb).trans_eq (by ring)

/-- Uniform row control on bounded frames. The constant is independent
of the entries of P and of its singular spectrum. -/
theorem ratio (i : I) (b : ℝ) (hb : 1 ≤ b) :
    ∃ K : ℝ, ∀ P U V : Basis I, Bound U.val b → Bound V.val b →
      Bound (V⁻¹).val b → Witness i b P U → Upper (V⁻¹*P*U : Basis I).val →
      ∀ j, |(V⁻¹*P*U : Basis I).val i j| ≤ K * |(V⁻¹*P*U : Basis I).val i i| := by
  let C := (level i).factorial * b^(level i)
  let d : ℝ := Fintype.card (Grade I (level i))
  let r := d * (d * (C * (b*C)) * C)
  refine ⟨d * (r * (level i).factorial),?_⟩
  intro P U V hu hv hv' hw h
  apply row_bound h i (b := r)
  have hP := matrix_bound (zero_le_one.trans hb) hv hw h
  have hh := ((hv'.compound (level i)).mul hP).mul (hu.compound (level i))
  rw [← compound_mul,← compound_mul,← Units.val_mul,← Units.val_mul] at hh
  intro a k
  refine (hh a k).trans_eq ?_
  unfold r C d
  ring

end Ratio

end LocalTest.Masked.Typical
end
