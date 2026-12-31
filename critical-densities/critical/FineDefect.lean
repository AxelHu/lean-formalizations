import VarianceJoin
import SquareDefect

/-! Thin cones give a uniform numerical error for the variance rate. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Quad

def slip : ℝ := 1/300000000

theorem small_distortion (u v : Path) :
    size (u++v) ≤ size u * size v * (1+slip) := by
  obtain ⟨b,c,pa,pb,pc,_,_,h⟩ := top_row u
  have t := narrow u
  have e : transverse u = b+c := by simp [transverse,h]
  rw [e] at t
  obtain ⟨l,r⟩ := narrow_column v
  have q := mul_le_mul_of_nonneg_right t (size_pos v).le
  have eq : size (u++v) = size u * size v + b*(word v first 1-word v 0 1) +
      c*(word v first 2-word v 0 2) := by
    unfold size
    rw [append,Function.comp_apply,Function.comp_apply,h]
    rfl
  rw [eq]
  unfold slip
  linarith only [q,mul_le_mul_of_nonneg_left l pb,mul_le_mul_of_nonneg_left r pc]

variable {p : ℝ}

theorem Range.fine_join (h : Range p) (u v : Path) :
    excess p u + excess p v - slip ≤ excess p (u++v) := by
  have e := log_le_log (size_pos _) (small_distortion u v)
  have g : 0 < 1+slip := by norm_num [slip]
  rw [log_mul (mul_pos (size_pos _) (size_pos _)).ne' g.ne',
    log_mul (size_pos _).ne' (size_pos _).ne'] at e
  unfold excess
  rw [mass_append,log_mul (h.mass_pos _).ne' (h.mass_pos _).ne']
  linarith only [e,log_le_sub_one_of_pos g]

theorem Range.fine_after (h : Range p) (u : Path) (m : ℕ) :
    excess p u + mean p m - slip ≤ avg p (excess p) m u := by
  have t := avg_mono h.1.le h.lt.le (f := fun v => excess p v + (excess p u - slip))
    (g := fun v => excess p (u++v)) (fun v => by linarith only [h.fine_join u v]) m []
  rw [avg_translate,← avg_shift,List.append_nil] at t
  unfold mean
  linarith only [t]

theorem Range.fine_avg (h : Range p) (n m : ℕ) :
    mean p n + mean p m - slip ≤ mean p (n+m) := by
  have t := avg_mono h.1.le h.lt.le (f := fun u => excess p u + (mean p m - slip))
    (g := avg p (excess p) m) (fun u => by linarith only [h.fine_after u m]) n []
  rw [avg_translate,← avg_add] at t
  unfold mean at *
  linarith only [t]

theorem Range.fine_center (h : Range p) (n m : ℕ) (u v : Path) :
    |centeredScore p (n+m) (u++v) - (centeredScore p n u + centeredScore p m v)| ≤ slip := by
  rw [abs_le]
  unfold centeredScore
  constructor <;> linarith only [h.fine_avg n m,(h.almost n m).2,
    h.fine_join u v,(h.join u v).2]

theorem square_payment {x y r : ℝ} (h : |x-y| ≤ slip) (a : 0 ≤ r) :
    (r-slip)*x^2+0 ≤ (r+slip)*y^2 + slip*(r^2/2) := by
  have e : r*(x^2-y^2) ≤ slip*r*|x+y| := by
    calc
      _ = r*((x-y)*(x+y)) := by ring
      _ ≤ r*(slip*|x+y|) := by
        apply mul_le_mul_of_nonneg_left _ a
        have t := le_abs_self ((x-y)*(x+y))
        rw [abs_mul] at t
        exact t.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))
      _ = _ := by ring
  have t : r*|x+y| ≤ r^2/2+x^2+y^2 := by
    linarith only [sq_nonneg (r-|x+y|),sq_abs (x+y),sq_nonneg (x-y)]
  linarith only [e,mul_le_mul_of_nonneg_left t (by norm_num [slip] : 0 ≤ slip)]

theorem compare_pairs {n m : ℕ} {f g : Path → Path → ℝ} {r : ℝ}
    (p0 : Range p) (h : ∀ u v, |f u v - g u v| ≤ slip) (a : 0 ≤ r) :
    (r-slip)*pairs p n m (fun u v => (f u v)^2) ≤
      (r+slip)*pairs p n m (fun u v => (g u v)^2) + slip*(r^2/2) := by
  have t := pairs_mono (n := n) (m := m) p0
    (f := fun u v => (r-slip)*(f u v)^2 + 0)
    (g := fun u v => (r+slip)*(g u v)^2 + slip*(r^2/2))
    (fun u v => square_payment (h u v) a)
  rwa [pairs_linear,pairs_linear,add_zero] at t

end Critical.Cantor.Walk
