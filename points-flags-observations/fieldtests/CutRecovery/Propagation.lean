import CutRecovery.Strips
import CutRecovery.Coordinates

/-! # A measurable frame from the tested edges of visible cuts -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Seen

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

def Reads (μ : Measure Ω) (b : Ω → B) (f : Ω → ℝ) : Prop :=
  ∃ r : B → ℝ, Measurable r ∧ ∀ᵐ x ∂μ, r (b x) = f x

variable {f g : Ω → ℝ}

lemma fixed_value (c : ℝ) : Reads μ b (fun _ ↦ c) :=
  ⟨fun _ ↦ c,measurable_const,ae_of_all _ fun _ ↦ rfl⟩

lemma Reads.change (hf : Reads μ b f) (h : ∀ᵐ x ∂μ, f x = g x) : Reads μ b g := by
  obtain ⟨r,hr,hf⟩ := hf
  refine ⟨r,hr,?_⟩
  filter_upwards [hf,h] with x hx hy
  exact hx.trans hy

lemma Reads.mul (hf : Reads μ b f) (hg : Reads μ b g) :
    Reads μ b (fun x ↦ f x * g x) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.mul hs,?_⟩
  filter_upwards [hf,hg] with x hx hy
  exact congrArg₂ (· * ·) hx hy

lemma Reads.add (hf : Reads μ b f) (hg : Reads μ b g) :
    Reads μ b (fun x ↦ f x + g x) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [hf,hg] with x hx hy
  exact congrArg₂ (· + ·) hx hy

lemma Reads.sub (hf : Reads μ b f) (hg : Reads μ b g) :
    Reads μ b (fun x ↦ f x - g x) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [hf,hg] with x hx hy
  exact congrArg₂ (· - ·) hx hy

/-- The graph is the only variable block of the projection. -/
def Visible (μ : Measure Ω) (b : Ω → B) (F : Ω → Frame n) (t : ℕ) : Prop :=
  ∀ i j, Reads μ b fun x ↦ proj (F x) t i j

theorem visible_of_graph (H : ∀ᵐ x ∂μ, Lower (F x)) {t : ℕ}
    (h : ∀ (i j : Fin n), t ≤ i.val → j.val < t →
      Reads μ b fun x ↦ proj (F x) t i j) : Visible μ b F t := by
  intro i j
  by_cases hi : i.val < t
  · apply (fixed_value ((1 : Square (Fin n)) i j)).change
    filter_upwards [H] with x hx
    exact (hx.head j hi).symm
  by_cases hj : j.val < t
  · exact h i j (le_of_not_gt hi) hj
  apply (fixed_value 0).change
  filter_upwards [H] with x hx
  exact (hx.tail i (le_of_not_gt hj)).symm

end Seen

section Chain

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

/-- The two strips need only be tested along the column under the pivot
and the row to its left. All other entries are fixed by triangularity. -/
structure Edges (μ : Measure Ω) (b : Ω → B) (F : Ω → Frame n) (k h : Fin n) : Prop where
  col : ∀ i, h < i → Reads μ b (fun x ↦ direction (F x) k h i k)
  row : ∀ j, j < k → Reads μ b (fun x ↦ direction (F x) k h h j)

theorem Edges.column {k h : Fin n} (e : Edges μ b F k h)
    (H : ∀ᵐ x ∂μ, Lower (F x)) (i) :
    Reads μ b fun x ↦ direction (F x) k h i k := by
  rcases lt_trichotomy i h with hi|rfl|hi
  · apply (fixed_value 0).change
    filter_upwards [H] with x hx
    rw [hx.new_column,hx.left i h hi]
  · apply (fixed_value 1).change
    filter_upwards [H] with x hx
    exact (hx.anchor _ _).symm
  exact e.col _ hi

theorem Edges.line {k h : Fin n} (e : Edges μ b F k h)
    (H : ∀ᵐ x ∂μ, Lower (F x)) (j) :
    Reads μ b fun x ↦ direction (F x) k h h j := by
  rcases lt_trichotomy j k with hj|rfl|hj
  · exact e.row _ hj
  · apply (fixed_value 1).change
    filter_upwards [H] with x hx
    exact (hx.anchor _ _).symm
  apply (fixed_value 0).change
  filter_upwards [H] with x hx
  rw [hx.new_row,hx.right k j hj]

theorem Edges.up {k h : Fin n} (e : Edges μ b F k h)
    (H : ∀ᵐ x ∂μ, Lower (F x)) (v : Visible μ b F h.val) :
    Visible μ b F (h.val+1) := by
  intro i j
  apply ((v i j).add ((e.column H i).mul
    ((fixed_value ((1 : Square (Fin n)) h j)).sub (v h j)))).change
  filter_upwards [H] with x hx
  exact (hx.advance k h i j).symm

theorem Edges.down {k h : Fin n} (e : Edges μ b F k h)
    (H : ∀ᵐ x ∂μ, Lower (F x)) (v : Visible μ b F (k.val+1)) :
    Visible μ b F k.val := by
  intro i j
  apply ((v i j).sub ((v i k).mul (e.line H j))).change
  filter_upwards [H] with x hx
  exact (hx.retreat k h i j).symm

/-- Propagation never calls the test at the empty or full flag. -/
def Spreads (μ : Measure Ω) (b : Ω → B) (F : Ω → Frame n) : Prop :=
  ∀ k h : Fin n, k.val + 1 = h.val → Visible μ b F h.val → Edges μ b F k h

theorem Spreads.all (e : Spreads μ b F) (H : ∀ᵐ x ∂μ, Lower (F x))
    {t : ℕ} (ht : 0 < t) (ht' : t < n) (hv : Visible μ b F t)
    (r : ℕ) (hr : r ≤ n) : Visible μ b F r := by
  rcases le_total r t with h|h
  · refine Nat.decreasingInduction' ?_ h hv
    intro a ha _ v
    exact (e ⟨a,by omega⟩ ⟨a+1,by omega⟩ rfl v).down H v
  revert hr
  induction r,h using Nat.le_induction with
  | base => exact fun _ ↦ hv
  | succ a ha ih =>
    intro hh
    have v := ih (by omega)
    exact (e ⟨a-1,by omega⟩ ⟨a,by omega⟩ (by simp; omega) v).up H v

theorem Spreads.entries (e : Spreads μ b F) (H : ∀ᵐ x ∂μ, Lower (F x))
    {t : ℕ} (ht : 0 < t) (ht' : t < n) (hv : Visible μ b F t)
    (i j : Fin n) : Reads μ b fun x ↦ (F x).val i j := by
  apply (e.all H ht ht' hv (j.val+1) j.isLt i j).change
  filter_upwards [H] with x hx
  exact hx.column _ _

end Chain

section Resolve

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]

/-- Only entries of the normalized direction in the variable rectangle
are tested. No hypothesis on the algebraic support of the missing flag. -/
def AngleTests (μ : Measure Ω) [IsProbabilityMeasure μ] (hb : Measurable b)
    (F : Ω → Frame n) : Prop :=
  ∀ k h : Fin n, k.val + 1 = h.val → Visible μ b F h.val →
    ∀ i j : Fin n, ((h < i ∧ j = k) ∨ (i = h ∧ j < k)) →
      ∀ δ, 0 < δ → NoGap μ hb (fun x ↦ direction (F x) k h i j) δ

lemma spread_of_angles {hb : Measurable b} (hF : BorelFrame F)
    (hs : AngleTests μ hb F) : Spreads μ b F := by
  intro k h hk hv
  have hm (i j) : Measurable fun x ↦ direction (F x) k h i j :=
    (hF i h).mul (hF.inverse k j)
  exact ⟨fun i hi ↦ read_slope hb (hm i k) (hs k h hk hv i k (.inl ⟨hi,rfl⟩)),
    fun j hj ↦ read_slope hb (hm h j) (hs k h hk hv h j (.inr ⟨rfl,hj⟩))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
lemma choose_entries (h : ∀ i j, Reads μ b (fun x ↦ (F x).val i j)) :
    ∃ A : B → Square (Fin n), (∀ i j, Measurable fun z ↦ A z i j) ∧
      ∀ᵐ x ∂μ, A (b x) = (F x).val := by
  unfold Reads at h
  choose r hr he using h
  refine ⟨fun z ↦ Matrix.of (fun i j ↦ r i j z),hr,?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (he i)] with x hx
  exact Matrix.ext hx

end Resolve

section Decoder

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

theorem frame_of_entries (h : ∀ i j, Reads μ b (fun x ↦ (F x).val i j)) :
    ∃ R : B → Frame n, BorelFrame R ∧ ∀ᵐ x ∂μ, F x = R (b x) := by
  classical
  obtain ⟨A,hm,ha⟩ := choose_entries h
  let R : B → Frame n := fun z ↦ if hu : IsUnit (A z) then hu.unit else 1
  refine ⟨R,?_,?_⟩
  · intro i j
    have he : MeasurableSet {z | IsUnit (A z)} := by
      simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun (measurable_det hm) measurable_const).compl
    have hx : (fun z ↦ (R z).val i j) = fun z ↦
        if IsUnit (A z) then A z i j else (1 : Square (Fin n)) i j := by
      funext z
      by_cases hu : IsUnit (A z) <;> simp [R,hu]
    rw [hx]
    exact Measurable.ite he (hm i j) measurable_const
  filter_upwards [ha] with x hx
  have hu : IsUnit (A (b x)) := hx.symm ▸ (F x).isUnit
  apply Units.ext
  rw [show R (b x) = hu.unit from dif_pos hu,hu.unit_spec,hx]

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]

theorem from_one_cut {hb : Measurable b} (hF : BorelFrame F)
    (H : ∀ᵐ x ∂μ, Lower (F x)) (hs : AngleTests μ hb F)
    {t : ℕ} (ht : 0 < t) (ht' : t < n) (hv : Visible μ b F t) :
    ∃ R : B → Frame n, BorelFrame R ∧ ∀ᵐ x ∂μ, F x = R (b x) :=
  frame_of_entries ((spread_of_angles hF hs).entries H ht ht' hv)

end Decoder

section Charts

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

lemma proj_m (hf : BorelFrame F) (r : ℕ) (i j : Fin n) :
    Measurable fun x ↦ proj (F x) r i j := by
  simp only [proj,of_apply]
  apply Finset.measurable_fun_sum
  intro a _
  by_cases ha : a.val < r
  · simp only [if_pos ha]
    exact (hf i a).mul (hf.inverse a j)
  simp only [if_neg ha]
  exact measurable_const

/-- A version on the entire reporting space, with no rank requirement
away from the observed set. -/
structure Readout (μ : Measure Ω) (b : Ω → B) (F : Ω → Frame n) (r : ℕ) where
  graph : B → Square (Fin n)
  reads : ∀ i j, Measurable fun z ↦ graph z i j
  sound : ∀ᵐ x ∂μ, graph (b x) = proj (F x) r

variable {r : ℕ}

theorem Visible.reader (h : Visible μ b F r) : Nonempty (Readout μ b F r) := by
  unfold Visible Reads at h
  choose a ha he using h
  refine ⟨fun z ↦ of (fun i j ↦ a i j z),ha,?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (he i)] with x hx
  exact Matrix.ext hx

def Readout.correct (Z : Readout μ b F r) := {x | Z.graph (b x) = proj (F x) r}

lemma Readout.good (Z : Readout μ b F r) (hb : Measurable b) (hf : BorelFrame F) :
    MeasurableSet Z.correct := by
  have he : Z.correct = ⋂ i, ⋂ j, {x | Z.graph (b x) i j = proj (F x) r i j} := by
    ext x
    simp only [correct,mem_setOf_eq,mem_iInter,Matrix.ext_iff]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_eq_fun ((Z.reads i j).comp hb) (proj_m hf _ _ _)

end Charts

end LocalTest.Masked.CutRecovery
end
