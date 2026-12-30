import PixelEvent
import CurveChart

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! Use a unit tolerance on each coordinate after subtracting
two visits. One separated coordinate already suffices. -/

def windows (T : Finset Pixel) :=
  ⋃ q ∈ T, {z : ℝ × ℝ | |z.1-q.1| ≤ 1 ∧ |z.2-q.2| ≤ 1}

def across (n : ℕ) : ℝ × ℝ := (units n,0)
def along (n : ℕ) : ℝ × ℝ := (0,units n)
def anchor (q : Pixel) : ℝ × ℝ := (q.1,q.2)

theorem windows_meas (T : Finset Pixel) : MeasurableSet (windows T) := by
  apply Finset.measurableSet_biUnion
  intro q _
  have a : Continuous fun z : ℝ × ℝ => |z.1-q.1| := by fun_prop
  have b : Continuous fun z : ℝ × ℝ => |z.2-q.2| := by fun_prop
  exact (measurableSet_le a.measurable measurable_const).inter
    (measurableSet_le b.measurable measurable_const)

def view (n : ℕ) (T : Finset Pixel) (q : ↥T) : Screen :=
  sheet (across n) (along n) (anchor q.val) (windows_meas T)

theorem single_window {T : Finset Pixel} (g : Separated T) {q r : Pixel}
    (u : q ∈ T) (v : r ∈ T) {x : ℝ}
    (a : |x-q.2| ≤ 1) (b : |x-r.2| ≤ 1) : q=r := by
  by_contra ne
  have l : (8:ℝ) ≤ |(q.2:ℝ) - r.2| := by exact_mod_cast (g _ u _ v ne).2
  have t := abs_le.mp a
  have z := abs_le.mp b
  have s : |(q.2:ℝ) - r.2| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  linarith

theorem horizontal {n : ℕ} {T : Finset Pixel} (h : 3 ≤ n)
    (g : Separated T) : Sparse (windows T) (across n) 1 (1/units n) := by
  classical
  intro z
  by_cases b : ∃ q ∈ T, |z.2-q.2| ≤ 1
  · obtain ⟨q,u,a⟩ := b
    refine ⟨{(q.1-z.1)/units n},by simp,?_⟩
    intro t ht
    simp only [windows,mem_iUnion,mem_setOf_eq,across,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero] at ht
    obtain ⟨r,v,c,d⟩ := ht
    rw [← single_window g u v a d] at c
    refine ⟨_,Finset.mem_singleton_self _,?_⟩
    rw [mem_Icc,← sub_div,← add_div,div_le_iff₀ (units_pos h),le_div_iff₀ (units_pos h)]
    constructor <;> linarith [abs_le.mp c]
  · refine ⟨∅,by simp,?_⟩
    intro t ht
    simp only [windows,mem_iUnion,mem_setOf_eq,across,Prod.snd_add,
      Prod.smul_snd,smul_eq_mul,mul_zero,add_zero] at ht
    obtain ⟨r,v,_,d⟩ := ht
    exact False.elim (b ⟨r,v,d⟩)

theorem view_thin {n : ℕ} {T : Finset Pixel} (h : 3 ≤ n)
    (g : Separated T) (q : ↥T) : (view n T q).Thin (2*(1/units n)) := by
  have t := sheet_thin (across n) (along n) (anchor q.val) (windows_meas T)
    (one_div_nonneg.mpr (units_pos h).le) (Or.inl (horizontal h g))
  simpa [view] using t

theorem view_visit {n : ℕ} {T : Finset Pixel} {q : ↥T}
    {p r : Pixel} {s t : ℝ} (a : visit n p q.val s)
    (u : r ∈ T) (b : visit n p r t) :
    (view n T q).f (t-s) (t^2-s^2) = 1 := by
  apply sheet_hit
  apply mem_iUnion.mpr
  refine ⟨r,mem_iUnion.mpr ⟨u,?_⟩⟩
  simp only [mem_setOf_eq,travel,anchor,across,along,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,
    add_zero,zero_add]
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [a.1.1,a.1.2,b.1.1,b.1.2]
  · apply abs_le.mpr
    constructor <;> linarith [a.2.1,a.2.2,b.2.1,b.2.2]

end FlagRecovery.Curve.Grid
