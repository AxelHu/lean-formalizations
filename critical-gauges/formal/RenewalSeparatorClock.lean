import RenewalApplications

/-! For a separator on the original state space, the two finite
strings are comparable by extension. It suffices to disclose the
two suffixes past their common part, at least one of which is empty. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*}

/-- Cancelling the known suffix of a product. -/
theorem trim_iff (g : A → X → X) (bij : ∀ i, Function.Bijective (g i))
    {v w : List A} {i j : ℕ} (eq : v.drop i = w.drop j) :
    branch g v = branch g w ↔ branch g (v.take i) = branch g (w.take j) := by
  have cut (s : List A) (k : ℕ) :
      branch g s = branch g (s.take k) ∘ branch g (s.drop k) := by
    funext x
    rw [Function.comp_apply,← branch_append,List.take_append_drop]
  rw [cut v i,cut w j,eq]
  exact (bijective_branch g bij (w.drop j)).surjective.injective_comp_right.eq_iff

theorem aligned_trim {v w : List (Option A)} (h : aligned v w) :
    v.take w.length = w.take v.length := by
  have a := h (min v.length w.length) (min_le_left _ _) (min_le_right _ _)
  rcases le_total v.length w.length with e|e
  · simpa only [min_eq_left e,List.take_length,List.take_of_length_le e] using a
  simpa only [min_eq_right e,List.take_length,List.take_of_length_le e] using a

theorem suffixes_iff (g : Option A → X → X) (bij : ∀ i, Function.Bijective (g i))
    {v w v' w' : List (Option A)} (h : aligned v w) (h' : aligned v' w')
    (left : v.drop w.length = v'.drop w'.length)
    (right : w.drop v.length = w'.drop v'.length) :
    branch g v = branch g v' ↔ branch g w = branch g w' := by
  rw [trim_iff g bij left,trim_iff g bij right,aligned_trim h,aligned_trim h']

theorem suffix_lengths (v w : List A) :
    ((v.drop w.length).length : ℝ) + (w.drop v.length).length =
      |(w.length : ℝ) - v.length| := by
  rw [List.length_drop,List.length_drop]
  rcases le_total v.length w.length with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]

namespace Blocks
variable [Finite A] (d : Blocks A) (f : A → X → X) (B : X → X)

/-- Finite-scale bound in terms of the exact mean mismatch. The
separator is seen in the original space and the letters are invertible. -/
theorem separator_mismatch (bij : ∀ i, Function.Bijective (f i)) (sep : Function.Bijective B)
    (n j : ℕ) :
    |positionBits d.raw (alphabet f id B) n - positionBits (d.returns f id B) Merged.act j| ≤
      2 + unitCost (Option A) * (∫ z, |ticks z - n| ∂draw d.law j) := by
  let g := alphabet f id B
  let M := draw d.law (n+j)
  let F := fixedWord (A := A) n
  let G := fun z : List (List A) => emit (z.take j)
  let P := report g F
  let Q := report (run f id B) (List.take j)
  let U := point (measurable_of_countable (fun z => (F z).drop (G z).length))
  let V := point (measurable_of_countable (fun z => (G z).drop (F z).length))
  have raw : MeasurePreserving F M (draw d.raw n) := d.raw_preserving n _ (by omega)
  have part : MeasurePreserving (List.take j) M (draw d.law j) := draw_take _ _ _ (by omega)
  have size : ∀ᵐ z ∂M, (F z).length = n :=
    (size_draw d.law (n+j)).mono fun _ h => fixed_size (by omega)
  have cp : FiniteCost M P := (pull_cost raw (position_cost d.raw_finite g n).1).1
  have cq : FiniteCost M Q :=
    (pull_cost part (position_cost d.law_finite (run f id B) j).1).1
  let L := fun z => |ticks (A := A) z - n|
  have il : Integrable (L ∘ List.take j) M :=
    part.integrable_comp_of_integrable (((d.duration_real j).1.sub (integrable_const _)).abs)
  have eq : ∀ᵐ z ∂M, ((U z).length : ℝ) + (V z).length = L (z.take j) := by
    filter_upwards [size] with z hz
    have a := suffix_lengths (F z) (G z)
    exact a.trans (congrArg (fun m : ℕ => |((G z).length : ℝ) - m|) hz)
  have iu : Integrable (fun z => ((U z).length : ℝ)) M := by
    refine il.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun _ => Nat.cast_nonneg _) ?_
    exact eq.mono fun _ hz => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq hz
  have iv : Integrable (fun z => ((V z).length : ℝ)) M := by
    refine il.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun _ => Nat.cast_nonneg _) ?_
    exact eq.mono fun _ hz => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans_eq hz
  have sum : (∫ z, ((U z).length : ℝ) ∂M) + (∫ z, ((V z).length : ℝ) ∂M) =
      ∫ z, L z ∂draw d.law j := by
    rw [← integral_add iu iv,← copy_integral part L]
    exact integral_congr_ae eq
  have cu := price U iu
  have cv := price V iv
  have ct := combined cu.1 cv.1
  have all : ∀ i, Function.Bijective (g i) := by
    rintro (_|i)
    · exact sep
    exact bij i
  have maps (z : List (List A)) : branch (run f id B) (z.take j) = branch g (G z) :=
    funext fun x => (emit_act f id B (z.take j) x).symm
  have via : ∀ᵐ x ∂M, ∀ᵐ y ∂M, (U.pair V) y = (U.pair V) x → (P y = P x ↔ Q y = Q x) := by
    refine ae_of_all _ fun x => ae_of_all _ fun y h => ?_
    unfold P Q
    rw [report_eq,report_eq,maps,maps]
    exact suffixes_iff g all (fit n j y) (fit n j x) (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [returns,merged_position,← observed _ _ _ raw,← observed _ _ _ part]
  refine (convert_both cp cq ct.1 via).trans (ct.2.trans ((add_le_add cu.2 cv.2).trans ?_))
  change _ ≤ 2 + unitCost (Option A) * (∫ z, L z ∂draw d.law j)
  rw [← sum]
  exact le_of_eq (by ring)

/-- The geometric clock has the required first two moments, hence
the explicit mismatch estimate has square-root order at j near nθ. -/
theorem separator_clock (bij : ∀ i, Function.Bijective (f i)) (sep : Function.Bijective B)
    (n j : ℕ) :
    |positionBits d.raw (alphabet f id B) n - positionBits (d.returns f id B) Merged.act j| ≤
      2 + unitCost (Option A) * ((Real.sqrt (j*d.miss) + |j - d.chance*n|) / d.chance) := by
  refine (d.separator_mismatch f B bij sep n j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (unitCost_pos _).le))
  exact (le_div_iff₀' d.chance_pos).mpr (d.fluctuation j n)

end Blocks
end Renewal
end
