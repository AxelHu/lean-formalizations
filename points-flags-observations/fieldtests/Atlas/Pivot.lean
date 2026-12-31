import Atlas.Spanning
import Mathlib.Tactic.GCongr

/-! # A common entry compares two compatible projective readings -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Amplitude

open Matrix

variable {J : Type*} [Fintype J]
/-- Maximum entry norm, regardless of the instance chosen for matrices. -/
def amp (A : Square J) := ‖flat A‖

theorem amp_bound (A : Square J) : Bound A (amp A) :=
  fun i j => norm_le_pi_norm (flat A) (i,j)

theorem Bound.amp_le {A : Square J} {b : ℝ} (h : Bound A b) (hb : 0 ≤ b) : amp A ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun ij => h ij.1 ij.2

theorem extreme [Nonempty J] (v : J → ℝ) : ∃ i, |v i| = ‖v‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    Finset.univ_nonempty
  exact ⟨i,le_antisymm (norm_le_pi_norm v i) ((pi_norm_le_iff_of_nonneg
    (abs_nonneg _)).2 (fun j => hi j (Finset.mem_univ _)))⟩

theorem Bound.row {A : Square J} {b : ℝ} (h : Bound A b) (hb : 0 ≤ b)
    (i : J) : ‖A i‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr (h i)

theorem Bound.col {A : Square J} {b : ℝ} (h : Bound A b) (hb : 0 ≤ b)
    (i : J) : ‖A.col i‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr (fun j => h j i)

theorem amp_scale {A : Square J} {x y : J → ℝ} {t : ℝ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (he : A *ᵥ x = t • y) : |t| ≤ Fintype.card J * amp A := by
  have h : ‖A *ᵥ x‖ ≤ Fintype.card J * amp A := by
    have ha : 0 ≤ amp A := norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Fintype.card J * amp A)).mpr
    intro i
    refine (eval_bound (A i) x).trans ?_
    rw [hx,mul_one]
    exact mul_le_mul_of_nonneg_left ((amp_bound A).row ha i) (Nat.cast_nonneg _)
  rwa [he,norm_smul,Real.norm_eq_abs,hy,mul_one] at h

variable [DecidableEq J] [Nonempty J]

theorem amp_pos (A : Basis J) : 0 < amp A.val := by
  apply norm_pos_iff.mpr
  intro h
  have h₀ : A.val = 0 := flat_injective h
  exact A.ne_zero h₀

theorem Fits.amp {P Q : Basis J} {K : ℝ} (h : Fits K P Q) (hk : 0 ≤ K) :
    Atlas.amp P.val ≤ Fintype.card J * (Atlas.amp Q.val * K) := by
  have h' := (amp_bound Q.val).mul h.2
  rw [← Units.val_mul,mul_inv_cancel_left] at h'
  exact h'.amp_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (amp_pos Q).le hk))

end Amplitude

section Minor

open Matrix

variable {J : Type*} [Fintype J]
def crossRow (u : J → ℝ) (A : Square J) (i j : J) : J → ℝ :=
  u i • A j - u j • A i

def wedge (u v : J → ℝ) (i j : J) : ℝ := u i * v j - u j * v i

theorem crossRow_eval (u : J → ℝ) (A : Square J) (i j : J) (z : J → ℝ) :
    crossRow u A i j ⬝ᵥ z = wedge u (A *ᵥ z) i j := by
  rw [crossRow,sub_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

theorem crossRow_right (u : J → ℝ) (A D : Square J) (i j k : J) :
    crossRow u (A * D) i j k = crossRow u A i j ⬝ᵥ D.col k := by
  rw [crossRow_eval]
  rfl

omit [Fintype J] in
theorem weighted_minor {t : ℝ} {x y : J → ℝ} (i j : J) :
    |wedge x (t • y) i j| = |t| * |wedge x y i j| := by
  rw [← abs_mul]
  congr 1
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

def Tracks (x : J → ℝ) (A : Square J) (r : ℝ) : Prop :=
  ∀ i j k, |crossRow x A i j k| ≤ r * amp A

variable [DecidableEq J]

/-- Transport of homogeneous residuals across a bounded right change
of coordinates. Both the relative matrix and its inverse are used. -/
theorem through [Nonempty J] {P Q : Basis J} {K c η : ℝ}
    (hk : 0 ≤ K) (hc : 0 < c) (hη : 0 ≤ η)
    (h : Fits K P Q) {x : J → ℝ}
    (hr : ∀ i j, c * ‖crossRow x P.val i j‖ ≤ Fintype.card J * amp P.val * η) :
    Tracks x Q.val ((Fintype.card J:ℝ)^3 * K^2 * η / c) := by
  intro i j k
  let D := (P⁻¹ * Q : Basis J).val
  have he : P.val * D = Q.val := by
    unfold D
    rw [← Units.val_mul,mul_inv_cancel_left]
  have h₁ : ‖crossRow x P.val i j‖ ≤ Fintype.card J * amp P.val * η / c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hr i j)
  have h₂ : ‖D.col k‖ ≤ K := h.1.col hk _
  have h₃ := amp_pos P
  rw [← he,crossRow_right,he]
  refine (eval_bound _ _).trans ?_
  calc
    _ ≤ (Fintype.card J:ℝ) * (Fintype.card J * amp P.val * η / c * K) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card J:ℝ) * (Fintype.card J * (Fintype.card J * (amp Q.val * K))
        * η / c * K) := by gcongr; exact h.amp hk
    _ = _ := by ring

end Minor

section Pivot

open Matrix

variable {J : Type*} [Fintype J]
/-- Compare two candidate readings by a single maximal entry.
No joint choice of dominant vectors across ranks is required. -/
theorem Tracks.pair [Nonempty J] [DecidableEq J] {x y : J → ℝ} {Q : Basis J}
    {r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : Tracks x Q.val r) (h' : Tracks y Q.val r) (i j : J) :
    |wedge x y i j| ≤ 3*r := by
  obtain ⟨⟨s,t⟩,he⟩ := extreme (flat Q.val)
  change |Q.val s t| = amp Q.val at he
  have h₀ : |x s| ≤ 1 := (norm_le_pi_norm x s).trans_eq hx
  have h₁ (l) : |y l| ≤ 1 := (norm_le_pi_norm y l).trans_eq hy
  have hk : Q.val s t * wedge x y i j =
      crossRow x Q.val i s t * y j - crossRow x Q.val j s t * y i -
        x s * crossRow y Q.val i j t := by
    simp only [wedge,crossRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hb (l m) : |crossRow x Q.val l s t * y m| ≤ r * amp Q.val := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h₁ m)).trans (h l s t)
  have hb' : |x s * crossRow y Q.val i j t| ≤ r * amp Q.val := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₀).trans (h' i j t)
  apply le_of_mul_le_mul_left _ (amp_pos Q)
  calc
    _ = |Q.val s t * wedge x y i j| := by rw [abs_mul,he]
    _ ≤ _ := by
      rw [hk]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub _ _) hb').trans ?_
      linarith [hb i j,hb j i]

end Pivot

section Ray

open MeasureTheory
open scoped ENNReal

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : Y → J → ℝ}
/-- The report matrix Q is compatible with y if a bounded right
perturbation sends most of the stationary input into the t-ball of y. -/
def Compatible (g : G → Basis I) (μ : Measure Y) (t : ℝ) (Q : G) (y : Y) : Prop :=
  ∃ P : G, Fits 2 (g P) (g Q) ∧ μ.real {x | t ≤ dist (P • x) y} < t

/-- A projective reading of the output. The lift need not be continuous.
The absolute minors are insensitive to both signs. -/
structure Ray (g : G → Basis I) (μ : Measure Y) (v : Y → J → ℝ) : Prop where
  unit : ∀ x, ‖v x‖ = 1
  regular : ∀ i j, Continuous fun z : Y × Y => |wedge (v z.1) (v z.2) i j|
  span : Spans μ v
  linear : ∃ (A : G → Basis J) (K : ℝ), 0 < K ∧
    (∀ P x, ∃ t : ℝ, (A P).val *ᵥ v x = t • v (P • x)) ∧
    (∀ P Q, Fits 2 (g P) (g Q) → Fits K (A P) (A Q))

omit [Nonempty J] [IsFiniteMeasure μ] in
theorem Ray.small [CompactSpace Y] (h : Ray g μ v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : J, ∀ x y : Y, dist x y < t →
      |wedge (v y) (v x) i j| ≤ η := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (h.regular i j)) η hη
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  intro x y hx
  have hd : dist (y,x) (y,y) < ε := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt hε (hx.trans ht.2)
  have hb := he hd
  change dist |wedge (v y) (v x) i j| |wedge (v y) (v y) i j| < η at hb
  have h0 : wedge (v y) (v y) i j = 0 := sub_eq_zero.mpr (mul_comm _ _)
  simpa [h0,Real.dist_eq] using hb.le

end Ray

section Agree

open MeasureTheory
open scoped ENNReal

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : Y → J → ℝ}
theorem Ray.agree [CompactSpace Y] (h : Ray g μ v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Q y z, Compatible g μ t Q y → Compatible g μ t Q z →
      ∀ i j, |wedge (v y) (v z) i j| ≤ ε := by
  obtain ⟨c,hc,hr⟩ := h.span.gauge
  obtain ⟨A,K,hk,ha,hb⟩ := h.linear
  let d : ℝ := Fintype.card J
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let η := ε*c/(3*d^3*K^2)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h.small hη,Ioo_mem_nhdsGT hc] with t ht ht'
  intro Q
  have hread (y) (hy : Compatible g μ t Q y) :
      Tracks (v y) (A Q).val (d^3*K^2*η/c) := by
    obtain ⟨P,hfit,hP⟩ := hy
    apply through hk.le hc hη.le (hb P Q hfit)
    intro i j
    have hp := amp_pos (A P)
    apply hr _ (hP.trans ht'.2) _ _ (by positivity)
    intro x hx
    have hx' := lt_of_not_ge (show ¬ t ≤ dist (P • x) y from hx)
    obtain ⟨b,he⟩ := ha P x
    rw [crossRow_eval,he,weighted_minor]
    exact mul_le_mul (amp_scale (h.unit x) (h.unit _) he) (ht i j _ _ hx')
      (abs_nonneg _) (by positivity)
  intro y z hy hz i j
  refine ((hread y hy).pair (h.unit y) (h.unit z) (hread z hz) i j).trans ?_
  exact le_of_eq (by unfold η; field_simp)

end Agree

end LocalTest.Masked.Atlas
end
