import SharpProbes

/-! ### SharpSimple -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Linear maps reading selected entries on the first subdiagonal.
They see exactly the corresponding moving directions at all points. -/

open Finset
open scoped Matrix.Norms.Operator

variable {d : ℕ} {x y : Col d}

def Nearest (x : Col d) := (rowIndex x).val = (colIndex x).val + 1

theorem nearest_entry (hx : Nearest x) (hn : y ≠ x) {Y : Mat d} (hy : Y ∈ cell d) :
    readEntry x (Y * direction y) = 0 := by
  rw [readEntry, Matrix.entryLinearMap_apply, direction]
  by_cases he : colIndex x = colIndex y
  · have hu := below y
    rw [← he] at hu
    have hne : rowIndex x ≠ rowIndex y := fun e => hn (index_unique e.symm he.symm)
    unfold Nearest at hx
    have ht : rowIndex x < rowIndex y := by omega
    rw [he, Matrix.mul_single_apply_same, hy.2 _ _ ht, zero_mul]
  · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ he _

def Only {V : Type} (J S : Finset V) := S ⊆ J

theorem simple_reading {J : Finset (Col d)} (h : ∀ a ∈ J, Nearest a) :
    ∃ L : Mat d →ₗ[ℝ] (Fin J.card → ℝ),
      Realizes direction (cell d) (Only J) L := by
  let e : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let L := LinearMap.pi (fun i : Fin J.card => readEntry (e.symm i).val)
  let T := L.toContinuousLinearMap
  have he (Y : Mat d) (i : Col d) (j : Fin J.card) :
      tangent direction L Y i j = readEntry (e.symm j).val (Y * direction i) := by
    change fderiv ℝ T Y (Y * direction i) j = _
    rw [T.hasFDerivAt.fderiv]
    rfl
  refine ⟨L, T.analyticAt, ?_, ?_⟩
  · intro S hs
    rw [Strong, Fintype.linearIndependent_iff]
    intro f hf i
    let j := e ⟨i.val, hs i.property⟩
    have hh := congrFun hf j
    rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_univ i)] at hh
    · simpa [he, j, evaluate] using hh
    · intro a _ hn
      have neq : a.val ≠ i.val := fun h' => hn (Subtype.ext h')
      simp [he, j, evaluate, neq]
  intro Y hy S hs a ha
  by_contra hn
  have hz : tangent direction L Y a = 0 := by
    ext j
    rw [he]
    have hne : a ≠ (e.symm j).val := by
      intro eq
      apply hn
      rw [eq]
      exact (e.symm j).property
    exact nearest_entry (Y := Y) (h _ (e.symm j).property) hne hy
  exact hs.ne_zero ⟨a, ha⟩ hz

theorem height_only {V : Type} [DecidableEq V] (J E : Finset V) :
    height (Only J) E = (E ∩ J).card := by
  apply le_antisymm
  · apply Finset.sup_le
    intro S hs
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hs
    exact card_le_card (subset_inter (mem_powerset.mp h₁) h₂)
  exact Finset.le_sup (f := Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, inter_subset_right⟩)

end SharpProbe
end

/-! ### SharpPositive -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Extremal gains for selecting a known list of columns. -/

open Finset
variable {V : Type} {I J : Finset V} {c : Costs V} {t : ℝ}

def surplus (q : V → ℝ) (J : Finset V) := ∑ a ∈ J, max (1 - q a) 0

theorem surplus_max {S : Finset V} (q : V → ℝ) (h : Only J S) :
    gain q 1 S ≤ surplus q J := by
  apply le_trans (b := surplus q S)
  · exact Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_right _ _)

theorem surplus_attained (q : V → ℝ) (J : Finset V) :
    ∃ S, Only J S ∧ gain q 1 S = surplus q J := by
  refine ⟨J.filter (fun i => 0 ≤ 1 - q i), filter_subset _ _, ?_⟩
  rw [gain, sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · exact (max_eq_left ‹_›).symm
  · exact (max_eq_right (le_of_not_ge ‹_›)).symm

variable [Fintype V]

theorem compare_surplus (h : ∀ A B : ℝ, 0 ≤ A → A ≤ B →
    surplus (c.quote A B) I - surplus (c.quote A B) J ≤ t) (z : Allowance) :
    value c (Only I) z - value c (Only J) z ≤ t := by
  rw [sub_le_comm]
  apply offer_lower
  rintro u ⟨A, B, ha, hb, hh⟩
  rw [sub_le_iff_le_add]
  refine offer_upper c z (I := Only I) (empty_subset I) ⟨A, B, ha, hb, ?_⟩
  intro U hu
  obtain ⟨S, hs, he⟩ := surplus_attained (c.quote A B) J
  linarith [hh S hs, h A B ha hb, surplus_max (c.quote A B) hu]

theorem compare_absolute (h : ∀ A B : ℝ, 0 ≤ A → A ≤ B →
    |surplus (c.quote A B) I - surplus (c.quote A B) J| ≤ t) (z : Allowance) :
    |value c (Only I) z - value c (Only J) z| ≤ t := by
  have h₁ := compare_surplus (I := I) (J := J) (c := c)
    (fun A B ha hb => (le_abs_self _).trans (h A B ha hb)) z
  have h₂ := compare_surplus (I := J) (J := I) (c := c) (t := t) (by
    intro A B ha hb
    linarith [(abs_le.mp (h A B ha hb)).1]) z
  exact abs_le.mpr ⟨by linarith, h₁⟩

theorem pair_gap {a b u B : ℝ}
    (hu : 0 ≤ u) (hv : u < 1) (hh : 0 ≤ B) (hb : 0 < b) (hl : b ≤ 1)
    (ha : a = b * (1-u)) (he : 2*b-a = 1-u) :
    |max (1-B*b) 0 + max (1-B*b) 0 - (max (1-B*a) 0 + max (1-B*1) 0)| ≤ u := by
  have hab : a ≤ b := by nlinarith
  have haB := mul_le_mul_of_nonneg_left hab hh
  have hbB := mul_le_mul_of_nonneg_left hl hh
  rw [mul_one] at hbB ⊢
  have hb' : 2*(B*b) - B*a = B*(1-u) := by linarith [congrArg (B * ·) he]
  have ha' : B*a = B*b*(1-u) := by rw [ha, mul_assoc]
  by_cases h : B ≤ 1
  · rw [max_eq_left (show 0 ≤ 1 - B*b by linarith),
        max_eq_left (show 0 ≤ 1 - B*a by linarith),
        max_eq_left (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [max_eq_right (show 1 - B ≤ 0 by linarith)]
  by_cases hk : B*b ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr hk), max_eq_left (show 0 ≤ 1 - B*a by linarith)]
    have hx := mul_le_mul_of_nonneg_right hk (add_nonneg zero_le_one hu)
    exact abs_le.mpr ⟨by linarith, by nlinarith⟩
  rw [max_eq_right (show 1 - B*b ≤ 0 by linarith)]
  have hx := mul_le_mul_of_nonneg_right (le_of_not_ge hk) (sub_nonneg.mpr hv.le)
  have hm : max (1-B*a) 0 ≤ u := max_le (by linarith) hu
  exact abs_le.mpr ⟨by linarith, by linarith [le_max_right (1-B*a) 0]⟩

end SharpProbe
end
