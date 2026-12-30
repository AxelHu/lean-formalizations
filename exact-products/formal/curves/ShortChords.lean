import CurveArea

/-! A displacement of parameter length at most 2r lies in a square
of side 16r in the unscaled plane of the two coefficients. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


abbrev spanBox (r : ℝ) := Icc (-8*r) (8*r)

variable (g : Screen) (r : ℝ)

def Screen.clip : Screen where
  f d e := (spanBox r ×ˢ spanBox r).indicator (Function.uncurry g.f) (d,e)
  meas := g.meas.indicator (measurableSet_Icc.prod measurableSet_Icc)
  pos := fun _ _ => indicator_nonneg (fun p _ => g.pos p.1 p.2) _
  le := fun d e => (indicator_le_self' (fun p _ => g.pos p.1 p.2) (d,e)).trans (g.le _ _)

theorem clip_le (d e : ℝ) : (g.clip r).f d e ≤ g.f d e :=
  indicator_le_self' (fun p _ => g.pos p.1 p.2) _

theorem clip_d {d : ℝ} (h : d ∉ spanBox r) (e : ℝ) : (g.clip r).f d e = 0 :=
  indicator_of_notMem (show (d,e) ∉ spanBox r ×ˢ spanBox r from fun q => h q.1) _

theorem clip_e {e : ℝ} (h : e ∉ spanBox r) (d : ℝ) : (g.clip r).f d e = 0 :=
  indicator_of_notMem (show (d,e) ∉ spanBox r ×ˢ spanBox r from fun q => h q.2) _

theorem clip_eq {s t : ℝ} (hs : s ∈ time) (ht : t ∈ time) (h : |t-s| ≤ 2*r) :
    (g.clip r).f (t-s) (t^2-s^2) = g.f (t-s) (t^2-s^2) := by
  have a : |t-s| ≤ 8*r := by linarith [abs_nonneg (t-s)]
  have b : |t^2-s^2| ≤ 8*r := by
    rw [sq_sub_sq,abs_mul]
    have p : |t+s| ≤ 4 := abs_le.mpr (by constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])
    calc
      _ ≤ 4*(2*r) := mul_le_mul p h (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have mem : (t-s,t^2-s^2) ∈ spanBox r ×ˢ spanBox r := by
    unfold spanBox
    rw [neg_mul]
    exact ⟨abs_le.mp a,abs_le.mp b⟩
  exact indicator_of_mem mem (Function.uncurry g.f)

theorem narrow {A : Set ℝ} {F : ℝ → ℝ} {u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (m : MeasurableSet A) (i : IntegrableOn F A)
    (onA : ∀ x ∈ A, F x ≤ u) (off : ∀ x ∉ spanBox r, F x = 0) :
    (∫ x in A, F x) ≤ 16*r*u := by
  have h : IntegrableOn ((spanBox r).indicator (fun _ => u)) A :=
    (show IntegrableOn (fun _ => u) (spanBox r) volume from integrable_const u).integrable_indicator
      measurableSet_Icc |>.integrableOn
  calc
    _ ≤ ∫ x in A, (spanBox r).indicator (fun _ => u) x := by
      apply setIntegral_mono_on i h m
      intro x hx
      by_cases yes : x ∈ spanBox r
      · rw [indicator_of_mem yes]
        exact onA x hx
      rw [indicator_of_notMem yes,off x yes]
    _ = volume.real (A ∩ spanBox r) * u := by
      rw [setIntegral_indicator (show MeasurableSet (spanBox r) from measurableSet_Icc),setIntegral_const,smul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hu
      apply (measureReal_mono (inter_subset_right (s := A) (t := spanBox r))
        isCompact_Icc.measure_lt_top.ne).trans
      unfold spanBox
      rw [volume_real_Icc,max_eq_left (by linarith)]
      linarith

theorem clip_area {u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (thin : g.Thin u) :
    (g.clip r).area ≤ 16*r*u := by
  have all := area_int (g.clip r)
  unfold Screen.area
  rcases thin with cols | rows
  · rw [integral_integral_swap all]
    refine narrow r hr hu measurableSet_Icc all.integral_prod_right ?_ ?_
    · intro e he
      refine le_trans ?_ (cols e he)
      exact integral_mono
        (bounded ((g.clip r).eval measurable_id measurable_const)
          (fun _ => (g.clip r).pos _ _) (fun _ => (g.clip r).le _ _))
        (bounded (g.eval measurable_id measurable_const)
          (fun _ => g.pos _ _) (fun _ => g.le _ _)) fun d => clip_le g r d e
    · intro e he
      simp [clip_e g r he]
  · refine narrow r hr hu measurableSet_Icc all.integral_prod_left ?_ ?_
    · intro d hd
      refine le_trans ?_ (rows d hd)
      exact integral_mono
        (bounded ((g.clip r).eval measurable_const measurable_id)
          ((g.clip r).pos d) ((g.clip r).le d))
        (bounded (g.eval measurable_const measurable_id) (g.pos d) (g.le d)) (clip_le g r d)
    · intro d hd
      simp [clip_d g r hd]

end FlagRecovery.Curve
