import Atlas.Pivot

/-! # Projective coordinates separating a compact space -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Choice

open MeasureTheory
open scoped ENNReal

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
    [Nonempty Y] [CompactSpace Y]
omit [IsFiniteMeasure μ] in
/-- Compactness only has to separate pairs at the accuracy being asked
for. Even for an infinite family of tests this costs finitely many. -/
theorem by_pairs (h : ∀ y z : Y, y ≠ z → ∃ U : Set (Y × Y),
    IsOpen U ∧ (y,z) ∈ U ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Q a b,
      Compatible g μ t Q a → Compatible g μ t Q b → (a,b) ∉ U) :
    Transfer g μ := by
  classical
  intro δ hδ
  let K : Set (Y × Y) := {p | δ ≤ dist p.1 p.2}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have hn (p : K) : p.val.1 ≠ p.val.2 := dist_pos.mp (hδ.trans_le p.property)
  choose U ho hu hh using fun p : K => h _ _ (hn p)
  have hc : K ⊆ ⋃ p, U p := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U ho hc
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ F, ∀ Q a b,
      Compatible g μ t Q a → Compatible g μ t Q b → (a,b) ∉ U p :=
    (eventually_all_finite F.finite_toSet).mpr (fun p _ => hh p)
  obtain ⟨t,ht,ht'⟩ := (he.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hg (Q : G) : ∃ a, (∃ x, Compatible g μ t Q x) → Compatible g μ t Q a := by
    by_cases h' : ∃ x, Compatible g μ t Q x
    · obtain ⟨x,hx⟩ := h'
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary Y,fun e => (h' e).elim⟩
  choose f hf using hg
  refine ⟨t,t,f,ht'.1,ht'.1,?_⟩
  intro P Q hp y hy
  by_contra! hb
  have hz : Compatible g μ t Q y := ⟨P,hp,hb⟩
  obtain ⟨p,hp',hU⟩ := mem_iUnion₂.mp (hF (show (f Q,y) ∈ K from hy))
  exact ht p hp' Q _ _ (hf Q ⟨y,hz⟩) hz hU

end Choice

section Flag

open MeasureTheory
open scoped ENNReal

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
    [Nonempty Y] [CompactSpace Y]
/-- A compact boundary separated by an arbitrary family of projective
coordinates. Each coordinate may have a different dimension, action
and exceptional set. There is no transversality requirement between
different ranks and no uniform estimate over the family. -/
theorem projective {R : Type*} {J : R → Type*} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] [∀ r, Nonempty (J r)] (v : ∀ r, Y → J r → ℝ)
    (h : ∀ r, Ray g μ (v r))
    (hs : ∀ y z : Y, y ≠ z → ∃ r i j, wedge (v r y) (v r z) i j ≠ 0) :
    Transfer g μ := by
  apply by_pairs
  intro y z hne
  obtain ⟨r,i,j,hr⟩ := hs y z hne
  let ε := |wedge (v r y) (v r z) i j| / 2
  have hp := abs_pos.mpr hr
  let U : Set (Y × Y) := {p | ε < |wedge (v r p.1) (v r p.2) i j|}
  refine ⟨U,isOpen_lt continuous_const ((h r).regular i j),half_lt_self hp,?_⟩
  filter_upwards [(h r).agree (half_pos hp)] with t ht
  intro Q a b ha hb
  exact not_lt.mpr (ht Q a b ha hb i j)

end Flag

section Squares

open Matrix

variable {J : Type*} [Fintype J]
variable {Y : Type*} [TopologicalSpace Y] {v : Y → J → ℝ}

omit [Fintype J] in
/-- The signed representative itself need not be continuous. -/
theorem regular_minor (hh : ∀ i j, Continuous (fun y => v y i * v y j))
    (i j : J) : Continuous (fun w : Y × Y => |wedge (v w.1) (v w.2) i j|) := by
  have he : ∀ w : Y × Y, |wedge (v w.1) (v w.2) i j| =
      √((v w.1 i * v w.1 i) * (v w.2 j * v w.2 j) -
        2 * (v w.1 i * v w.1 j) * (v w.2 i * v w.2 j) +
        (v w.1 j * v w.1 j) * (v w.2 i * v w.2 i)) := by
    intro w
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    unfold wedge
    ring
  simp_rw [he]
  exact ((((hh _ _).comp continuous_fst).mul ((hh _ _).comp continuous_snd) |>.sub
    ((continuous_const.mul ((hh _ _).comp continuous_fst)).mul
      ((hh _ _).comp continuous_snd))).add
      (((hh _ _).comp continuous_fst).mul ((hh _ _).comp continuous_snd))).sqrt

theorem same_line [Nonempty J] {x y : J → ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ i j, wedge x y i j = 0) : ∀ i j, x i*x j = y i*y j := by
  obtain ⟨k,hk⟩ := extreme x
  rw [hx] at hk
  have hk' : x k ≠ 0 := abs_pos.mp (hk.symm ▸ zero_lt_one)
  have eq : y = (y k / x k) • x := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hk']
    linarith [show x k * y i - x i * y k = 0 from he k i]
  have hq : |y k / x k| = 1 := by
    conv_lhs at hy => rw [eq,norm_smul,Real.norm_eq_abs,hx,mul_one]
    exact hy
  have hs : (y k / x k)^2 = 1 := by rw [← sq_abs,hq,one_pow]
  intro i j
  apply Eq.symm
  calc
    y i * y j = (y k / x k)^2 * (x i * x j) := by
      rw [congrFun eq i,congrFun eq j]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [hs,one_mul]

end Squares

end LocalTest.Masked.Atlas
end
