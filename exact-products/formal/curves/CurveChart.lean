import MassCharge
import Mathlib.Tactic.Abel

/-! The two displacement vectors can have very different lengths.
Only the vector in the tested direction requires a list bound. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Restrict to a line with velocity a. The interval centres can be
chosen afresh on each line and need not depend measurably on it. -/
def Sparse (L : Set V) (a : V) (K : ℕ) (w : ℝ) :=
  ∀ z : V, ∃ S : Finset ℝ, S.card ≤ K ∧
    ∀ t : ℝ, z + t • a ∈ L → ∃ c ∈ S, t ∈ Icc (c-w) (c+w)

def travel (a b : V) (t : ℝ) := t • a + t^2 • b

variable (a b z : V) {L : Set V} (h : MeasurableSet L)

def sheet (h : MeasurableSet L) : Screen where
  f d e := ((fun p : ℝ × ℝ => z + (p.1 • a + p.2 • b)) ⁻¹' L).indicator
    (fun _ => (1:ℝ)) (d,e)
  meas := by
    have c : Continuous (fun p : ℝ × ℝ => z + (p.1 • a + p.2 • b)) := by fun_prop
    exact measurable_const.indicator (c.measurable h)
  pos := fun d e => indicator_nonneg (fun _ _ => zero_le_one) _
  le := fun d e => indicator_le_self' (fun _ _ => zero_le_one) _

theorem sheet_hit (s t : ℝ) (hz : z + (travel a b t - travel a b s) ∈ L) :
    (sheet a b z h).f (t-s) (t^2-s^2) = 1 := by
  unfold sheet
  dsimp only
  rw [indicator_of_mem]
  change z + ((t-s) • a + (t^2-s^2) • b) ∈ L
  rw [sub_smul,sub_smul,show t • a - s • a + (t^2 • b - s^2 • b) =
    travel a b t - travel a b s by unfold travel; abel]
  exact hz

omit [MeasurableSpace V] [BorelSpace V] in
theorem Sparse.interval {K : ℕ} {w : ℝ} (p : Sparse L a K w)
    (hw : 0 ≤ w) (lo hi : ℝ) :
    volume.real ({t | z+t • a ∈ L} ∩ Icc lo hi) ≤ (K:ℝ)*(2*w) := by
  obtain ⟨S,sz,ok⟩ := p z
  let I := fun c => Icc (c-w) (c+w)
  have sub : {t | z+t • a ∈ L} ∩ Icc lo hi ⊆ ⋃ c ∈ S, I c := by
    intro t ht
    obtain ⟨c,hc,wc⟩ := ok t ht.1
    exact mem_iUnion₂.mpr ⟨c,hc,wc⟩
  have fin : volume (⋃ c ∈ S, I c) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le S I).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun c _ => isCompact_Icc.measure_lt_top
  refine (measureReal_mono sub fin).trans ((measureReal_biUnion_finset_le S I).trans ?_)
  calc
    _ = ∑ _ ∈ S, 2*w := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show I i = Icc (i-w) (i+w) by rfl,volume_real_Icc,max_eq_left (by linarith)]
      ring
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity)

theorem sheet_thin {K : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (p : Sparse L a K w ∨ Sparse L b K w) :
    (sheet a b z h).Thin (K*(2*w)) := by
  classical
  rcases p with p | p
  · left
    intro e _
    let Z := z+e • b
    let A := {d : ℝ | Z+d • a ∈ L}
    have m : MeasurableSet A :=
      (show Continuous (fun d : ℝ => Z+d • a) by fun_prop).measurable h
    have eq : (fun d => (sheet a b z h).f d e) = A.indicator (fun _ => 1) := by
      ext d
      change (if z+(d • a+e • b) ∈ L then (1:ℝ) else 0) =
        (if Z+d • a ∈ L then (1:ℝ) else 0)
      rw [show z+(d • a+e • b) = Z+d • a by unfold Z; abel]
    rw [eq,integral_indicator_const _ m,measureReal_restrict_apply m,smul_eq_mul,mul_one]
    exact Sparse.interval a Z p hw _ _
  · right
    intro d _
    let Z := z+d • a
    let A := {e : ℝ | Z+e • b ∈ L}
    have m : MeasurableSet A :=
      (show Continuous (fun e : ℝ => Z+e • b) by fun_prop).measurable h
    have eq : (fun e => (sheet a b z h).f d e) = A.indicator (fun _ => 1) := by
      ext e
      change (if z+(d • a+e • b) ∈ L then (1:ℝ) else 0) =
        (if Z+e • b ∈ L then (1:ℝ) else 0)
      rw [show z+(d • a+e • b) = Z+e • b by unfold Z; abel]
    rw [eq,integral_indicator_const _ m,measureReal_restrict_apply m,smul_eq_mul,mul_one]
    exact Sparse.interval b Z p hw _ _

end FlagRecovery.Curve
