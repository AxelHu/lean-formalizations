import Radial.Intervals
import Directions.Affine

/-! # One measurable rule at the actual mesh -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Accept

open LocalTest.Masked.FirstCut

variable {d N : ℕ} {r D R T : ℝ} {J : Type*}
    {g : Address d → J → Finset (Address d)}

/-- Thicken the entire joint atom. This also handles points on the
boundary of their coarse cell, without a preliminary grid translation. -/
def accepted (r D : ℝ) (N : ℕ) (g : Address d → J → Finset (Address d)) :
    Set (J × Block d) :=
  {p | ∃ z : Block d, index r z ∈ g (index (r*N) z) p.1 ∧ dist p.2 z < D * r}

theorem accepted_m [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] :
    MeasurableSet (accepted r D N g) := by
  let Y := fun j ↦ ⋃ z : Block d, ⋃ _ : index r z ∈ g (index (r*N) z) j, ball z (D*r)
  have hu : accepted r D N g = ⋃ j, {j} ×ˢ Y j := by
    ext p
    simp [Y,accepted,mem_ball]
  rw [hu]
  apply MeasurableSet.iUnion
  intro j
  have ho : IsOpen (Y j) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  exact (measurableSet_singleton j).prod ho.measurableSet

theorem accepted_of_near {j : J} {y u : Block d}
    (h : (j,y) ∈ capture (atom (index (r*N)) (index r)) g) (hu : dist u y < D*r) :
    (j,u) ∈ accepted r D N g := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (show y ∈ cells _ (g c j) from hc)
  have he' : (index (r*N) y,index r y) = (c,i) := he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  exact ⟨y,hi,hu⟩

end Accept

section Reach

open LocalTest.Masked.FirstCut

variable {d N : ℕ} {r D R T : ℝ} {J : Type*}
    {g : Address d → J → Finset (Address d)}

def spread (d : ℕ) (T : ℝ) := (2*T+5)^d

theorem reachable (hr : 0 < r) (ht : 0 ≤ T) (y : Block d) :
    ∃ V : Finset (Address d), (V.card:ℝ) ≤ spread d T ∧
      ∀ z, dist z y ≤ T*r → index r z ∈ V := by
  obtain ⟨Q,hq,hQ⟩ := rectangle (m := d) (fun _ ↦ T+1) fun _ ↦ by positivity
  refine ⟨Q.image (fun i ↦ i + index r y),?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hq
    apply hq.trans_eq
    unfold spread
    congr 1
    ring
  intro z hz
  refine Finset.mem_image.mpr ⟨index r z - index r y,hQ _ ?_,sub_add_cancel _ _⟩
  intro i
  have hi := (dist_pi_le_iff (mul_nonneg ht hr.le)).mp hz i
  rw [Real.dist_eq,abs_le] at hi
  have hx := slack (x := z i) hr
  have hy := slack (x := y i) hr
  simp only [FirstCut.index,Pi.sub_apply,Int.cast_sub]
  rw [abs_le]
  constructor <;> rw [← mul_le_mul_iff_of_pos_right hr] <;>
    linarith only [hi.1,hi.2,hx.1,hx.2,hy.1,hy.2]

theorem fine (hr : 0 < r) {z y v : Block d} {s : ℝ}
    (hz : dist z (y + (r*s) • v) ≤ (R-1/2)*r) :
    ‖middle 1 (index r z) - (r⁻¹ • y + s • v)‖ ≤ R := by
  have hm : r • middle 1 (index r z) = middle r (index r z) := by
    funext i
    simp only [Pi.smul_apply,middle,smul_eq_mul]
    ring
  rw [← mul_le_mul_iff_of_pos_left hr,← Real.norm_of_nonneg hr.le,← norm_smul,
    Real.norm_of_nonneg hr.le,smul_sub,hm,smul_add,smul_inv_smul₀ hr.ne',smul_smul,← dist_eq_norm]
  apply (dist_triangle _ z _).trans
  rw [dist_comm _ z]
  exact (add_le_add (cube_near hr z) hz).trans_eq (by ring)

end Reach

section Displaced

open LocalTest.Masked.FirstCut

variable {d N : ℕ} {r D R T : ℝ} {J : Type*}
    {g : Address d → J → Finset (Address d)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → ℝ} {W : J → Ω → ℝ} {v : J → Block d}
    {h H S L ρ B q b : ℝ} {K : ℕ}

/-- The geometric approximation and the observed direction. The
large rotation or contraction estimates concern this step alone. -/
def Motion (v : J → Block d) (r D R T S : ℝ) (N : ℕ)
    (y : Block d) (b t : ℝ) (j : J) (u : Block d) : Prop :=
  D*r + dist u y ≤ T*(r*N) ∧
  ∃ s : ℝ, S ≤ |s| ∧ t = log |s| + b ∧
    D*r + dist u (y + (r*s) • v j) ≤ (R-1/2)*r

theorem translate {y : Block d} {V : Finset (Address d)}
    (hc : ∀ z, dist z y ≤ T*(r*N) → index (r*N) z ∈ V)
    (hr : 0 < r) {j : J} {u : Block d} {t : ℝ}
    (hu : (j,u) ∈ accepted r D N g) (hm : Motion v r D R T S N y b t j u) :
    Strike g (fun _ ↦ middle 1) (fun _ ↦ v) (fun _ ↦ r⁻¹ • y) V S R b j t := by
  obtain ⟨z,hz,hd⟩ := hu
  obtain ⟨ht,s,hs,he,h⟩ := hm
  rw [dist_comm] at hd
  have hb (x : Block d) : dist z x ≤ D*r + dist u x :=
    (dist_triangle _ u _).trans (add_le_add hd.le le_rfl)
  exact ⟨_,hc z ((hb _).trans ht),s,hs,he,_,hz,fine hr ((hb _).trans h)⟩

/-- At a fixed tail and frozen first return portion, use the
unrestricted law. A good event need not be independent of the
radius, the direction, or the tested point. -/
theorem displaced [Fintype J] (P : ∀ j, Modes μ a (W j) h H q)
    (hh : 0 < h) (hk : 0 < K) (hc : K * h ≤ H) (hw : K * h * ρ ≤ S)
    (hb : (∑ j, ∫ x, W j x ∂μ) ≤ B)
    (hr : 0 < r) (hnt : 0 < N) (ht : 0 ≤ T) (hs : 0 < S) (hl : 0 ≤ L)
    (hn : ∀ c j, Narrow (middle 1) (v j) R L ρ (g c j))
    {y : Block d} {test : Ω → J × Block d} {E : Set Ω}
    (he : ∀ x ∈ E, 1 ≤ W (test x).1 x ∧
      Motion v r D R T S N y b (a x) (test x).1 (test x).2) :
    μ.real (E ∩ test ⁻¹' accepted r D N g) ≤
      cost (Fintype.card J) K B (spread d T) L q := by
  obtain ⟨V,hv,hV⟩ := reachable (show 0 < r*N by positivity) ht y
  apply hit P hh hk hc hw hb hv hs hl (X := fun _ ↦ middle 1) (v := fun _ ↦ v)
    hn (Z := fun _ ↦ r⁻¹ • y) (b := b)
  intro x hx
  exact ⟨_,(he x hx.1).1,translate hV hr hx.2 (he x hx.1).2⟩

end Displaced

end LocalTest.Masked.Radial
end
