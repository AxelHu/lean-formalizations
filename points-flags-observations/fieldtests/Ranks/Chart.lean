import Ranks.Minors

/-! # The lower chart and its differential families -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Frame

variable {d k : ℕ}

theorem at_position {i j : Fin (d+1)} (h : j < i) :
    ∃ x : Col d, rowIndex x = i ∧ colIndex x = j := by
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h))
  by_cases hj : j = 0
  · exact ⟨Sum.inl a,rfl,hj.symm⟩
  obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  exact ⟨Sum.inr ⟨(b,a),Fin.succ_lt_succ_iff.mp h⟩,rfl,rfl⟩

def lower (d : ℕ) : (Col d → ℝ) →ₗ[ℝ] Mat d where
  toFun x := ∑ j : Col d, x j • direction j
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

def frame (z : Col d → ℝ) := (1 : Mat d) + lower d z

def data (Y : Mat d) (j : Col d) := readEntry j Y

lemma data_frame (z : Col d → ℝ) : data (frame z) = z := by
  funext i
  have hi : readEntry i 1 = 0 := by
    change (1 : Mat d) (rowIndex i) (colIndex i) = 0
    simp [(below i).ne']
  rw [data,frame,map_add,hi,zero_add]
  change readEntry i (∑ j : Col d, z j • direction j) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [evaluate]
  intro j _ hj
  simp [evaluate,hj]

lemma upper (z : Col d → ℝ) {i j : Fin (d+1)} (h : i ≤ j) :
    frame z i j = (1 : Mat d) i j := by
  let f := Matrix.entryLinearMap ℝ ℝ i j
  change f (1 + ∑ x : Col d, z x • direction x) = f 1
  rw [map_add,map_sum]
  suffices (∑ x : Col d, f (z x • direction x)) = 0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  intro x _
  have ht : ¬ (rowIndex x = i ∧ colIndex x = j) := by
    rintro ⟨rfl,rfl⟩
    exact (below x).not_ge h
  rw [map_smul]
  simp [f,direction,ht]

theorem frame_mem (z : Col d → ℝ) : frame z ∈ SharpProbe.cell d := by
  constructor
  · intro i
    rw [upper z le_rfl,Matrix.one_apply_eq]
  intro i j h
  rw [upper z h.le,Matrix.one_apply_ne h.ne]

lemma frame_data {Y : Mat d} (h : Y ∈ SharpProbe.cell d) : frame (data Y) = Y := by
  ext i j
  rcases lt_trichotomy i j with h₁ | rfl | h₁
  · rw [(frame_mem _).2 i j h₁,h.2 i j h₁]
  · rw [(frame_mem _).1 i,h.1 i]
  obtain ⟨x,rfl,rfl⟩ := at_position h₁
  exact congrFun (data_frame (data Y)) x

theorem frame_analytic (z : Col d → ℝ) : AnalyticAt ℝ frame z :=
  analyticAt_const.add ((lower d).toContinuousLinearMap.analyticAt _)

end Frame

section Fields

variable {d k : ℕ}
variable {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)} {μ : Measure (Col d → ℝ)}

def columnsAt (H : Mat d → Fin k → ℝ) (x : Col d → ℝ) :=
  tangent direction H (frame x)

def familyOn (H : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ)) :=
  chartFamily direction (frame '' U) H

theorem entries (h : ∀ z ∈ U, AnalyticAt ℝ H (frame z)) (x : Col d → ℝ) (hx : x ∈ U)
    (j : Col d) : AnalyticAt ℝ (fun y ↦ columnsAt H y j) x :=
  (tangent_analytic (h x hx) (direction j)).comp (frame_analytic x)

lemma match_family : familyOn H U = possible (columnsAt H) U := by
  funext S
  apply propext
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hs⟩
    exact ⟨x,hx,hs⟩
  rintro ⟨x,hx,hs⟩
  exact ⟨frame x,⟨x,hx,rfl⟩,hs⟩

theorem full_frame (d : ℕ) : frame '' (univ : Set (Col d → ℝ)) = SharpProbe.cell d := by
  ext Y
  constructor
  · rintro ⟨z,_,rfl⟩
    exact frame_mem z
  intro h
  exact ⟨data Y,mem_univ _,frame_data h⟩

/-- No sign or separation condition on prices. The equality
used below is an equality of finite families prior to pricing. -/
structure Matches (H : Mat d → Fin k → ℝ) (I : Finset (Col d) → Prop)
    (x : Col d → ℝ) : Prop where
  eq : I = Strong (columnsAt H x)
  rank : height I = Columns.rk (columnsAt H x)
  read : ∀ (s : Spectrum d) (z : Allowance),
    value s.cost I z = value s.cost (Strong (columnsAt H x)) z

theorem ae_matches (hμ : AnalyticNull μ U) (h : ∀ x ∈ U, AnalyticAt ℝ H (frame x)) :
    ∀ᵐ x ∂μ, x ∈ U → Matches H (familyOn H U) x := by
  rw [match_family]
  filter_upwards [simultaneous hμ (entries h)] with x hx
  intro hu
  rw [hx hu]
  exact ⟨rfl,from_family _,fun _ _ ↦ rfl⟩

theorem ae_full (hμ : AnalyticNull μ univ) (h : ∀ Y ∈ SharpProbe.cell d, AnalyticAt ℝ H Y) :
    ∀ᵐ x ∂μ, Matches H (chartFamily direction (SharpProbe.cell d) H) x := by
  have hf := ae_matches hμ (fun x _ ↦ h _ (frame_mem x))
  unfold familyOn at hf
  rw [full_frame] at hf
  exact hf.mono fun x hx ↦ hx (mem_univ x)

theorem ae_read (hμ : AnalyticNull μ univ) (h : ∀ Y ∈ SharpProbe.cell d, AnalyticAt ℝ H Y) :
    ∀ᵐ x ∂μ, genericRank H = Columns.rk (columnsAt H x) ∧
      ∀ (s : Spectrum d) (z : Allowance),
        SharpProbe.observed s H z = value s.cost (Strong (columnsAt H x)) z := by
  filter_upwards [ae_full hμ h] with x hx
  exact ⟨hx.rank,hx.read⟩

end Fields

end LocalTest.Masked.Ranks
end
