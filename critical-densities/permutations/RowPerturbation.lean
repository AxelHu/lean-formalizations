import GeometricResponse
import Mathlib.Tactic.Positivity

/-! ### OrderCone -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! The projective recursion for a normalized row (1,x,y). -/

structure Row where
  x : ℝ
  y : ℝ
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  bound : x+y ≤ 1/2000

def zero : Row := ⟨0,0,le_rfl,le_rfl,by norm_num⟩

def off (P : Row) := (5+P.x+P.y)/M

lemma off_range (P : Row) : 5/M ≤ off P ∧ off P ≤ 5.0005/M := by
  unfold off M
  constructor <;> linarith [P.x0,P.y0,P.bound]

lemma off_pos (P : Row) : 0 < off P :=
  lt_of_lt_of_le (by norm_num [M]) (off_range P).1

def update (e c x : ℝ) := (c*x + 5*e)/(1+e)

def advance (e : ℝ) (P : Row) (he : 0 ≤ e) (hu : e ≤ 5.0005/M) : Row where
  x := update e a P.x
  y := update e b P.y
  x0 := div_nonneg (add_nonneg (mul_nonneg (by norm_num [a]) P.x0) (by linarith)) (by linarith)
  y0 := div_nonneg (add_nonneg (mul_nonneg (by norm_num [b]) P.y0) (by linarith)) (by linarith)
  bound := by
    unfold update
    rw [← add_div, div_le_iff₀ (by linarith : 0 < 1+e)]
    unfold M at hu
    unfold a b
    linarith [P.bound,P.y0]

def move (P : Row) (bit : Bool) : Row :=
  if bit then advance (off P) P (off_pos P).le (off_range P).2
  else advance 0 P le_rfl (by norm_num [M])

lemma xsmall (P : Row) : P.x ≤ 1/2000 := by linarith [P.y0,P.bound]
lemma ysmall (P : Row) : P.y ≤ 1/2000 := by linarith [P.x0,P.bound]

lemma start_gap {c x e : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2000) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hl : 5/M ≤ e) (hh : e ≤ 5.0005/M) :
    24.997/M ≤ update e c x - update 0 c x ∧
    update e c x - update 0 c x ≤ 25.003/M := by
  have hx1 : c*x ≤ 1/2000 := (mul_le_of_le_one_left hx hc').trans hu
  have hx0 := mul_nonneg hc hx
  have he : 0 ≤ e := (show (0:ℝ) ≤ 5/M by norm_num [M]).trans hl
  have hd : 0 < 1+e := by linarith
  have hs : update e c x - update 0 c x = (5 - c*x)*e/(1+e) := by
    unfold update
    simp only [mul_zero, add_zero, div_one]
    field_simp
    ring
  rw [hs, le_div_iff₀ hd, div_le_iff₀ hd]
  have hmul := mul_le_mul_of_nonneg_right hx1 he
  have hmn := mul_nonneg hx0 he
  unfold M at *
  constructor <;> linarith

end PermutationGap
end

/-! ### OrderCompare -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! Direct differences avoid differentiation of an invariant law. -/

def bump (P : Row) (i : Bool) := if i then off P else 0

lemma bump_pos (P : Row) (i : Bool) : 0 ≤ bump P i ∧ bump P i ≤ 5.0005/M := by
  cases i
  · norm_num [bump,M]
  · exact ⟨(off_pos P).le,(off_range P).2⟩

lemma bump_diff {P Q : Row} (hx : 0 ≤ Q.x - P.x) (hy : 0 ≤ Q.y - P.y) (i : Bool) :
    0 ≤ bump Q i - bump P i ∧
    bump Q i - bump P i ≤ (Q.x - P.x + (Q.y - P.y)) / M := by
  cases i <;> norm_num [bump,off,M] <;> (try constructor) <;> linarith

lemma move_x (P : Row) (i : Bool) : (move P i).x = update (bump P i) a P.x := by
  cases i <;> rfl

lemma move_y (P : Row) (i : Bool) : (move P i).y = update (bump P i) b P.y := by
  cases i <;> rfl

lemma update_eq {x c e : ℝ} (he : 0 ≤ e) :
    update e c x * (1+e) = c*x + 5*e := div_mul_cancel₀ _ (by linarith)

def Step (c d s z : ℝ) : Prop :=
  k*c*d ≤ z ∧ z ≤ c*d + (5/M)*s

lemma compare_single {x y c e g s : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ y-x)
    (hx : 0 ≤ update e c x) (hx' : update e c x ≤ 1/2000)
    (he : 0 ≤ e) (hg : g ≤ 5.0005/M) (hm : 0 ≤ g-e) (hs : g-e ≤ s/M) :
    Step c (y-x) s (update g c y - update e c x) := by
  have hp : 0 ≤ g := by linarith
  have hid : (update g c y - update e c x)*(1+g) =
      c*(y-x) + (5-update e c x)*(g-e) := by
    linarith [update_eq (c := c) (x := y) hp, update_eq (c := c) (x := x) he]
  have hn := mul_nonneg hc hd
  have hu := mul_nonneg (show 0 ≤ 5-update e c x by linarith) hm
  have h0 : 0 ≤ update g c y - update e c x :=
    nonneg_of_mul_nonneg_left (by linarith : 0 ≤
      (update g c y - update e c x)*(1+g)) (by linarith)
  have hk : k*(1+g) ≤ 1 := by
    unfold k
    unfold M at *
    linarith
  constructor
  · apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+g)
    linarith [mul_le_mul_of_nonneg_right hk hn]
  · have h2 : 5 * (g-e) ≤ (5/M)*s := by
      unfold M at *
      linarith
    linarith [mul_nonneg hx hm, mul_nonneg h0 hp]

theorem compare_rows {P Q : Row} (hx : 0 ≤ Q.x-P.x) (hy : 0 ≤ Q.y-P.y) (i : Bool) :
    Step a (Q.x-P.x) (Q.x-P.x+(Q.y-P.y)) ((move Q i).x-(move P i).x) ∧
    Step b (Q.y-P.y) (Q.x-P.x+(Q.y-P.y)) ((move Q i).y-(move P i).y) := by
  obtain ⟨hl,hu⟩ := bump_diff hx hy i
  constructor
  · rw [move_x, move_x]
    apply compare_single (by norm_num [a]) hx _ _ (bump_pos P i).1 (bump_pos Q i).2 hl hu
    · rw [← move_x]; exact (move P i).x0
    · rw [← move_x]; exact xsmall _
  · rw [move_y, move_y]
    apply compare_single (by norm_num [b]) hy _ _ (bump_pos P i).1 (bump_pos Q i).2 hl hu
    · rw [← move_y]; exact (move P i).y0
    · rw [← move_y]; exact ysmall _

end PermutationGap
end

/-! ### OrderDecay -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! Propagation through an arbitrary number of identical future digits. -/

def linear (j : ℕ) := 10/(M*r) * j * r^j

structure Bounds (c : ℝ) (j : ℕ) (d : ℝ) : Prop where
  pos : 0 ≤ d
  low : 24.997/M * (k*c)^j ≤ d
  high : d ≤ 25.003/M * r^j
  sharp : d ≤ 25.003/M * (c^j + linear j)

variable {c d s z : ℝ} {j : ℕ}

lemma linear_step (j : ℕ) :
    linear (j+1) = r*linear j + 10/M * r^j := by
  unfold linear
  rw [pow_succ, Nat.cast_succ]
  have hM : M ≠ 0 := by norm_num [M]
  have hr : r ≠ 0 := by norm_num [r]
  field_simp

lemma begin_bounds (h : 24.997/M ≤ d ∧ d ≤ 25.003/M) : Bounds c 0 d := by
  have hp := le_trans (show 0 ≤ 24.997/M by norm_num [M]) h.1
  refine ⟨hp, ?_, ?_, ?_⟩
  · simpa only [pow_zero,mul_one] using h.1
  · simpa only [pow_zero,mul_one] using h.2
  · simpa [linear] using h.2

lemma propagate (h : Bounds c j d) (hs : s ≤ 2*(25.003/M * r^j))
    (hc : 0 ≤ c) (hm : c+10/M ≤ r) (hz : Step c d s z) :
    Bounds c (j+1) z := by
  have hk : 0 ≤ k*c := mul_nonneg (by norm_num [k,M]) hc
  have h0 : 0 ≤ 10/M := by norm_num [M]
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 5/M by norm_num [M])
  have hl : 0 ≤ linear j := by unfold linear M r; positivity
  have hr : 0 ≤ 25.003/M * r^j := by unfold M r; positivity
  obtain ⟨h2,h3⟩ := hz
  refine ⟨(mul_nonneg hk h.pos).trans h2,?_,?_,?_⟩
  · rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h.low hk]
  · rw [pow_succ]
    have h4 := mul_le_mul_of_nonneg_right hm hr
    have h5 := mul_le_mul_of_nonneg_left h.high hc
    unfold M at *
    linarith
  · rw [linear_step, pow_succ]
    have hb : 0 ≤ 25.003/M * linear j := mul_nonneg (by norm_num [M]) hl
    have h4 := mul_le_mul_of_nonneg_right (show c ≤ r by linarith) hb
    have h5 := mul_le_mul_of_nonneg_left h.sharp hc
    unfold M at *
    linarith

def PairBound (j : ℕ) (P Q : Row) :=
  Bounds a j (Q.x-P.x) ∧ Bounds b j (Q.y-P.y)

lemma starts (P : Row) : PairBound 0 (move P false) (move P true) := by
  obtain ⟨hl,hu⟩ := off_range P
  exact ⟨begin_bounds (start_gap P.x0 (xsmall P) (by norm_num [a]) (by norm_num [a]) hl hu),
    begin_bounds (start_gap P.y0 (ysmall P) (by norm_num [b]) (by norm_num [b]) hl hu)⟩

theorem PairBound.push {P Q : Row} (h : PairBound j P Q) (i : Bool) :
    PairBound (j+1) (move P i) (move Q i) := by
  obtain ⟨ha,hb⟩ := compare_rows h.1.pos h.2.pos i
  have hs : Q.x-P.x+(Q.y-P.y) ≤ 2*(25.003/M * r^j) := by linarith [h.1.high,h.2.high]
  exact ⟨propagate h.1 hs (by norm_num [a]) (by norm_num [a,M,r]) ha,
    propagate h.2 hs (by norm_num [b]) (by norm_num [b,M,r]) hb⟩

end PermutationGap
end

/-! ### OrderResponse -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! A common suffix squeezes every directional response. -/

def Responsive (g : Row → ℝ) : Prop :=
  ∀ P Q : Row, 0 ≤ Q.x-P.x → 0 ≤ Q.y-P.y →
    0.9999/M*(Q.x-P.x+(Q.y-P.y)) ≤ g Q-g P ∧
    g Q-g P ≤ 1.0001/M*(Q.x-P.x+(Q.y-P.y))

lemma lower_nn (j : ℕ) : 0 ≤ lower j := by
  have hk : 0 ≤ k := by norm_num [k,M]
  unfold lower wave a b M r
  positivity

theorem PairBound.response {P Q : Row} {g : Row → ℝ} {j : ℕ}
    (h : PairBound j P Q) (hg : Responsive g) :
    lower j ≤ g Q-g P ∧ g Q-g P ≤ upper j := by
  obtain ⟨hl,hh⟩ := hg P Q h.1.pos h.2.pos
  have ha := h.1.low
  have hb := h.2.low
  have hc := h.1.sharp
  have hd := h.2.sharp
  have hp : 0 ≤ (k*a)^j + (k*b)^j := by
    have hk : 0 ≤ k := by norm_num [k,M]
    unfold a b
    positivity
  have hq : 0 ≤ a^j+b^j+20/(M*r)*j*r^j := by
    unfold a b M r
    positivity
  unfold lower upper wave
  unfold linear at hc hd
  unfold M at *
  unfold r at *
  constructor <;> linarith

end PermutationGap
end
