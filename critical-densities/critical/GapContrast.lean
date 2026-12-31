import InnerDigit
import CriticalDigits
import FutureScore

/-! A certified interval for the conditional gap and its contribution
to the predictable quadratic variation, for any remaining depth. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real

def contrast (p a : ℝ) := log (1-p) - log p + log a

theorem contrast_form {p d a : ℝ} (r : Range p) (e : 0 < d) (f : 0 < a) :
    contrast p a = log (firstRatio p) - log (secondRatio p d) +
      4*log (4/3) + log (a*(3/5)/d) := by
  rw [contrast,firstRatio,secondRatio,log_mul (div_pos r.1 e).ne' (by norm_num),
    log_pow,log_div r.left.ne' (by norm_num),log_div r.1.ne' e.ne',
    log_div (mul_pos f (by norm_num)).ne' e.ne',log_mul f.ne' (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  ring

def minGap : ℝ := 13391625054/10^10
def maxGap : ℝ := 13391625070/10^10

theorem low_contrast : minGap ≤ contrast upperPoint minChange := by
  rw [contrast_form upper_good (by norm_num [lowFactor] : 0 < lowFactor)
    (by norm_num [minChange] : 0 < minChange)]
  let x := minChange*(3/5)/lowFactor
  have px : 0 < x := by norm_num [x,minChange,lowFactor]
  have t := tangent px (by norm_num : (0:ℝ) < 1)
  rw [log_one] at t
  have l : -2/10^12 ≤ log x := by
    have b : (-2/10^12)*x ≤ x-1 := by norm_num [x,minChange,lowFactor]
    apply le_of_mul_le_mul_right _ px
    linarith only [b,t]
  unfold minGap
  linarith only [log_first_high.1,log_second_high.2,log_unit.1,l]

theorem high_contrast : contrast lowerPoint maxChange ≤ maxGap := by
  rw [contrast_form lower_good (by norm_num [highFactor] : 0 < highFactor)
    (by norm_num [maxChange] : 0 < maxChange)]
  let x := maxChange*(3/5)/highFactor
  have px : 0 < x := by norm_num [x,maxChange,highFactor]
  have r : x-1 ≤ 336/10^12 := by norm_num [x,maxChange,highFactor]
  have u := (log_le_sub_one_of_pos px).trans r
  unfold maxGap
  linarith only [log_first_low.2,log_second_low.1,log_unit.2,u]

variable {p q : ℝ}

theorem contrast_decreasing (a : Range p) (b : Range q) (h : p ≤ q) (d : ℝ) :
    contrast q d ≤ contrast p d := by
  have e := log_le_log b.left (sub_le_sub_left h 1)
  unfold contrast
  linarith only [e,log_le_log a.1 h]

theorem Centered.inner_gap (h : Centered p) (u v : Path) :
    let x := excess p ((u++[false])++v)
    let y := excess p ((u++[true])++v)
    minGap ≤ x-y ∧ x-y ≤ maxGap := by
  obtain ⟨l,r⟩ := digits h.rate
  have left := low_contrast.trans
    (contrast_decreasing h.1 upper_good r.le minChange)
  have right := (contrast_decreasing lower_good h.1 l.le maxChange).trans high_contrast
  have pa : 0 < minChange := by norm_num [minChange]
  have pb : 0 < maxChange := by norm_num [maxChange]
  obtain ⟨a,b⟩ := inner_change u v
  have x := log_le_log (mul_pos pa (size_pos _)) a
  have y := log_le_log (size_pos _) b
  rw [log_mul pa.ne' (size_pos _).ne'] at x
  rw [log_mul pb.ne' (size_pos _).ne'] at y
  dsimp only [excess]
  have head (i : Bool) : log (mass p (i::v)) = log (weight p i) + log (mass p v) :=
    log_mul (h.1.weight_pos i).ne' (h.1.mass_pos v).ne'
  simp only [List.append_assoc,List.singleton_append,mass_append,
    log_mul (h.1.mass_pos _).ne' (h.1.mass_pos _).ne',head,weight,
    Bool.false_eq_true,↓reduceIte]
  unfold contrast at left right
  constructor <;> linarith only [x,y,left,right]

theorem Centered.conditional_gap (h : Centered p) (u : Path) (n : ℕ) :
    minGap ≤ future p n (u++[false]) - future p n (u++[true]) ∧
    future p n (u++[false]) - future p n (u++[true]) ≤ maxGap := by
  let f := fun v => excess p ((u++[false])++v)
  let g := fun v => excess p ((u++[true])++v)
  have l := avg_mono h.1.1.le h.1.lt.le (f := fun v => g v + minGap)
    (g := f) (fun v => by dsimp [f,g]; linarith only [(h.inner_gap u v).1]) n []
  have r := avg_mono h.1.1.le h.1.lt.le (f := f)
    (g := fun v => g v + maxGap)
    (fun v => by dsimp [f,g]; linarith only [(h.inner_gap u v).2]) n []
  unfold f g at l r
  rw [avg_translate,← avg_shift p (excess p) n (u++[false]),
    ← avg_shift p (excess p) n (u++[true]),List.append_nil,List.append_nil] at l r
  unfold future
  constructor <;> linarith only [l,r]

end Critical.Cantor.Walk
