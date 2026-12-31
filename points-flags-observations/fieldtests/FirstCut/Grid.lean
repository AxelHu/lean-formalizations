import FirstCut.Bound

/-! # Rectangular charts and sampled ball bounds -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Address

open Matrix

variable {m d : ℕ} {r q : ℝ}

abbrev Address (d : ℕ) := Fin d → ℤ

/-- Integer addresses in the original reference system. -/
def index (r : ℝ) (x : Block d) : Address d := fun i ↦ ⌊x i / r⌋

def corner (r : ℝ) (z : Address d) : Block d := fun i ↦ z i * r

lemma index_m (r : ℝ) : Measurable (index (d := d) r) :=
  measurable_pi_lambda _ fun i ↦ ((show Measurable fun x : Block d ↦ x i from measurable_pi_apply i).div_const r).floor

lemma slack {x : ℝ} (hr : 0 < r) :
    0 ≤ x - (⌊x / r⌋:ℝ) * r ∧ x - (⌊x / r⌋:ℝ) * r < r := by
  have h := (le_div_iff₀ hr).mp (Int.floor_le (x/r))
  have l := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x/r))
  constructor <;> linarith

lemma near_corner (hr : 0 < r) (x : Block d) : dist x (corner r (index r x)) < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  exact (abs_of_nonneg (slack (x := x i) hr).1).trans_lt (slack hr).2

lemma same_address {x y : Block d} (hr : 0 < r) (h : index r x = index r y) :
    dist x y < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq,abs_lt]
  have he : ⌊x i / r⌋ = ⌊y i / r⌋ := congrFun h i
  have hl := slack (x := x i) hr
  rw [he] at hl
  have hy := slack (x := y i) hr
  constructor <;> linarith [hl.1,hl.2,hy.1,hy.2]

/-- One extra cell per side suffices for rounding. -/
lemma close_address {x y : Block d} (hr : 0 < r) (h : dist x y ≤ 2*r) (i : Fin d) :
    |((index r x i - index r y i : ℤ) : ℝ)| ≤ 3 := by
  have hi := (dist_pi_le_iff (by positivity : 0 ≤ 2*r)).mp h i
  rw [Real.dist_eq,abs_le] at hi
  have hx := slack (x := x i) hr
  have hy := slack (x := y i) hr
  simp only [index,Int.cast_sub]
  rw [abs_le]
  constructor <;> rw [← mul_le_mul_iff_of_pos_right hr] <;>
    linarith only [hi.1,hi.2,hx.1,hx.2,hy.1,hy.2]

end Address

section Box

variable {m : ℕ}

/-- A product bound is essential here. Replacing all sides by the
longest one loses the difference of the Lyapunov sums. -/
lemma rectangle (b : Block m) (hb : ∀ i, 0 ≤ b i) :
    ∃ V : Finset ((Fin m → ℤ)), (V.card : ℝ) ≤ ∏ i, (2*b i+3) ∧
      ∀ z : (Fin m → ℤ), (∀ i, |(z i : ℝ)| ≤ b i) → z ∈ V := by
  let r (i : Fin m) := ⌈b i⌉
  let T (i : Fin m) := Finset.Icc (-r i) (r i)
  refine ⟨Fintype.piFinset T,?_,?_⟩
  · rw [Fintype.card_piFinset,Nat.cast_prod]
    apply Finset.prod_le_prod (fun i _ ↦ Nat.cast_nonneg _)
    intro i _
    have hr : 0 ≤ r i := Int.ceil_nonneg (hb i)
    have h' : ((T i).card : ℤ) = r i+1-(-r i) := Int.card_Icc_of_le _ _ (by omega)
    have hc := congrArg (fun z : ℤ ↦ (z : ℝ)) h'
    push_cast at hc
    have ht : (r i : ℝ) < b i+1 := Int.ceil_lt_add_one _
    linarith
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have he := abs_le.mp ((hz i).trans (Int.le_ceil (b i)))
  apply Finset.mem_Icc.mpr
  exact_mod_cast he

end Box

section Net

variable {d m : ℕ} {r q : ℝ}

def gridCost (d : ℕ) (q : ℝ) (w : Block m) : ℝ :=
  (∏ i, (2 * (w i / q) + 5)) * 9^d

/-- Count cells of side r intersecting a tube of radius r around
the image of a box. There is no preferred orientation of its image. -/
theorem tube_list (hr : 0 < r) (hq : 0 < q) (w : Block m) (hw : ∀ i, 0 ≤ w i)
    (f : Block m → Block d)
    (h : ∀ x y, dist x y < q → dist (f x) (f y) ≤ r) :
    ∃ V : Finset (Address d), (V.card : ℝ) ≤ gridCost d q w ∧
      ∀ z, (∃ x, (∀ i, |x i| ≤ w i) ∧ dist z (f x) ≤ r) → index r z ∈ V := by
  obtain ⟨A,ha,hfit⟩ := rectangle (fun i ↦ w i / q + 1) fun i ↦
    add_nonneg (div_nonneg (hw i) hq.le) zero_le_one
  obtain ⟨B,hb,hs⟩ := rectangle (m := d) (fun _ ↦ 3) (fun _ ↦ by norm_num)
  let label (p : Address m × Address d) := index r (f (corner q p.1)) + p.2
  refine ⟨(A ×ˢ B).image label,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
    rw [Finset.card_product,Nat.cast_mul]
    have ha' : (A.card : ℝ) ≤ ∏ i, (2 * (w i / q) + 5) := by
      apply ha.trans_eq
      apply Finset.prod_congr rfl
      intro i _
      ring
    have hb' : (B.card : ℝ) ≤ 9 ^ d := by
      norm_num at hb
      exact hb
    exact mul_le_mul ha' hb' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha')
  rintro z ⟨x,hx,hz⟩
  let y := f (corner q (index q x))
  have hzy : dist z y ≤ 2*r := by
    rw [two_mul]
    exact (dist_triangle z (f x) y).trans (add_le_add hz (h _ _ (near_corner hq x)))
  refine Finset.mem_image.mpr ⟨(index q x,index r z - index r y),Finset.mem_product.mpr
    ⟨hfit _ ?_,hs _ (close_address hr hzy)⟩,add_sub_cancel _ _⟩
  intro i
  apply LocalTest.Masked.Atlas.floor_bound
  rw [abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_right (hx i) hq.le

end Net

section LocalInput

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

variable {m : ℕ} {u : B → Block m}

namespace Survey
variable (P : Survey k Ω B W (Address m))

/-- Tube charts depend on the word. Both the grid and the point law
use the same, fixed map to coordinates. -/
def ListedBy (u : B → Block m) : Prop :=
  ∀ a, ∃ (t : ℕ) (q : ℝ) (w : Block t) (f : Block t → Block m),
    0 < q ∧ (∀ i, 0 ≤ w i) ∧ ENNReal.ofReal (gridCost m q w) ≤ P.sizes.count ∧
    (∀ x y, dist x y < q → dist (f x) (f y) ≤ P.sizes.diameter) ∧
    ∀ z, (z,a) ∈ P.compatible →
      ∃ x, (∀ i, |x i| ≤ w i) ∧ dist (u z) (f x) ≤ P.sizes.diameter

theorem counted_by (he : P.label = index P.sizes.diameter ∘ u)
    (h : P.ListedBy u) : P.Counted := by
  intro a
  obtain ⟨_,_,_,_,hq,hw,hc,hf,hh⟩ := h a
  obtain ⟨V,hn,hl⟩ := tube_list P.sizes.output hq _ hw _ hf
  refine ⟨V,?_,fun z hz ↦ he.symm ▸ hl (u z) (hh z hz)⟩
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal hn).trans hc

omit [IsProbabilityMeasure μ] in
theorem light_of_local (hb : Measurable b) (hu : Measurable u)
    (he : P.label = index P.sizes.diameter ∘ u)
    (hl : ∀ x ∈ P.good, μ.map (u ∘ b) (ball (u (b x)) P.sizes.diameter) ≤ P.sizes.light) :
    P.Light μ b := by
  intro x hx
  have h := hl x hx
  rw [Measure.map_apply (hu.comp hb) measurableSet_ball] at h
  apply le_trans _ h
  apply measure_mono
  intro y hy
  apply mem_ball.mpr
  apply same_address P.sizes.output
  change P.label (b y) = P.label (b x) at hy
  rw [he] at hy
  exact hy

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W]

/-- This sufficient condition requires two ball probabilities evaluated
at the actual draw, with no conditional law inside a mesh cell. -/
theorem ready_of_local (hb : Measurable b) (hu : Measurable u)
    (he : P.label = index P.sizes.diameter ∘ u) (hs : P.ListedBy u)
    (ha : P.Accurate b j d δ) (hg : P.Geometry b)
    (hl : ∀ x ∈ P.good, μ.map (u ∘ b) (ball (u (b x)) P.sizes.diameter) ≤ P.sizes.light)
    (hm : ∀ x ∈ P.good, P.localMass μ x ≤ P.sizes.small)
    (hc : P.joint μ b ≪ P.prior μ b)
    (hf : ∀ᵐ x ∂μ, x ∈ P.good →
      (P.joint μ b).rnDeriv (P.prior μ b) (b x,P.word x) ≤ P.sizes.density) :
    P.Ready μ b j d δ :=
  ⟨ha,hg,P.counted_by he hs,P.light_of_local hb hu he hl,P.spread_of_local hm,hc,hf⟩

end Survey

end LocalInput

end LocalTest.Masked.FirstCut
end
