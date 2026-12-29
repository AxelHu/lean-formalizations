import CantorReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A local test along the most slowly contracting coordinate, using only
limits of scalar differences on the prescribed cone.
-/
noncomputable section
namespace Critical.Cantor
open Filter Topology

def shrink (n : ℕ) (x : Point) : Point :=
  ![(3/5)^n * x 0, (1/2)^n * x 1, (45/101)^n * x 2]

theorem shrink_zero (x : Point) : shrink 0 x = x := by
  ext i
  fin_cases i <;> norm_num [shrink]
  rfl

theorem shrink_succ (n : ℕ) (x : Point) : shrink (n+1) x = left (shrink n x) := by
  ext i
  fin_cases i <;> norm_num [left,shrink,pow_succ] <;> ring

variable {K : Set Point}

theorem Attractor.shrinks (k : Attractor K) (n : ℕ) : Set.MapsTo (shrink n) K K := by
  intro x hx
  induction n with
  | zero => rwa [shrink_zero]
  | succ n ih => rw [shrink_succ]; exact k.in_left ih

theorem shrink_dist (n : ℕ) (x y : Point) : dist (shrink n x) (shrink n y) ≤ dist x y := by
  induction n with
  | zero => rw [shrink_zero,shrink_zero]
  | succ n ih =>
    rw [shrink_succ,shrink_succ]
    exact (left_dist _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])

def scale (n : ℕ) (x y : Point) := (3/5 : ℝ)^n*(y 0-x 0)

theorem scale_pos {x y : Point} (n : ℕ) (h : Forward x y) : 0 < scale n x y :=
  mul_pos (by positivity) (sub_pos.mpr h.1)

structure Leading (K : Set Point) (f : Point → ℝ) (a d : ℝ) : Prop where
  value : ∀ x : ℕ → Point, (∀ n, x n ∈ K) →
    Tendsto (fun n => f (shrink n (x n))) atTop (𝓝 a)
  slope : ∀ x y : ℕ → Point, (∀ n, x n ∈ K) → (∀ n, y n ∈ K) →
    (∀ n, Forward (x n) (y n)) →
    Tendsto (fun n => (f (shrink n (y n)) - f (shrink n (x n))) / scale n (x n) (y n))
      atTop (𝓝 d)

namespace Leading
variable {f g : Point → ℝ} {a b d e : ℝ}

theorem const (a : ℝ) : Leading K (fun _ => a) a 0 where
  value _ _ := tendsto_const_nhds
  slope _ _ _ _ _ := by simp only [sub_self,zero_div]; exact tendsto_const_nhds

theorem add (h : Leading K f a d) (u : Leading K g b e) :
    Leading K (fun x => f x + g x) (a+b) (d+e) where
  value x hx := (h.value x hx).add (u.value x hx)
  slope x y hx hy p := by
    refine ((h.slope x y hx hy p).add (u.slope x y hx hy p)).congr' ?_
    exact Eventually.of_forall fun n => by ring

theorem mul (h : Leading K f a d) (u : Leading K g b e) :
    Leading K (fun x => f x * g x) (a*b) (a*e+d*b) where
  value x hx := (h.value x hx).mul (u.value x hx)
  slope x y hx hy p := by
    refine (((h.value y hy).mul (u.slope x y hx hy p)).add
      ((h.slope x y hx hy p).mul (u.value x hx))).congr' ?_
    exact Eventually.of_forall fun n => by ring

theorem multiple (h : Leading K f a d) (r : ℝ) :
    Leading K (fun x => r * f x) (r*a) (r*d) := by
  simpa only [zero_mul,add_zero] using (const r).mul h

theorem neg (h : Leading K f a d) : Leading K (fun x => -f x) (-a) (-d) := by
  simpa only [neg_one_mul] using h.multiple (-1)

theorem square (h : Leading K f a d) (c : ℝ) :
    Leading K (fun x => (f x-c)^2) ((a-c)^2) (2*(a-c)*d) := by
  have u := h.add (const (-c))
  have w := u.mul u
  simp only [add_zero, ← sub_eq_add_neg, ← sq] at w
  convert w using 1
  ring

theorem squeeze_power {v r : ℝ} (hv : 0 ≤ v) (hr : v < 1)
    (f : ℕ → ℝ) (h : ∀ n, |f n| ≤ v^n * r) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) h ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hv hr).mul_const r

theorem coordinates (k : Attractor K) (i : Fin 3) (r : ℝ) (p : 0 < r) (q : r < 1)
    (form : ∀ n x, shrink n x i = r^n*x i) (x : ℕ → Point) (hx : ∀ n, x n ∈ K) :
    Tendsto (fun n => shrink n (x n) i) atTop (𝓝 0) := by
  apply squeeze_power p.le q _ (r := 3)
  intro n
  have a := coord (x n) 0 i
  simp only [Pi.zero_apply,sub_zero] at a
  rw [form,abs_mul,abs_of_nonneg (pow_nonneg p.le _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.le _)
  rw [abs_le]
  constructor <;> linarith [k.bounded _ (hx n)]

theorem first (k : Attractor K) : Leading K (fun x => x 0) 0 1 where
  value := coordinates k 0 (3/5) (by norm_num) (by norm_num) (by intros; rfl)
  slope x y _ _ p := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    rw [eq_div_iff (scale_pos n (p n)).ne']
    simp only [scale, shrink, Matrix.cons_val_zero]
    ring

theorem transverse (k : Attractor K) (i : Fin 3) (r : ℝ) (p : 0 < r) (q : r < 3/5)
    (form : ∀ n x, shrink n x i = r^n*x i)
    (width : ∀ x y, Forward x y → |y i-x i| ≤ 10*(y 0-x 0)) :
    Leading K (fun x => x i) 0 0 where
  value := coordinates k i r p (by linarith) form
  slope x y _ _ b := by
    apply squeeze_power (v := r/(3/5)) (r := 10) (by positivity) (by linarith)
    intro n
    rw [form,form,← mul_sub,abs_div,abs_mul,abs_of_nonneg (pow_nonneg p.le _),
      abs_of_pos (scale_pos _ (b n)),div_pow,div_le_iff₀ (scale_pos _ (b n))]
    refine (mul_le_mul_of_nonneg_left (width _ _ (b n)) (pow_nonneg p.le _)).trans_eq ?_
    unfold scale
    have nz : (0:ℝ) < (3/5)^n := by positivity
    field_simp

theorem second (k : Attractor K) : Leading K (fun x => x 1) 0 0 :=
  transverse k 1 (1/2) (by norm_num) (by norm_num) (by intros; rfl) fun _ _ h => h.2.1

theorem last (k : Attractor K) : Leading K (fun x => x 2) 0 0 :=
  transverse k 2 (45/101) (by norm_num) (by norm_num) (by intros; rfl) fun _ _ h => h.2.2

theorem increases (h : Leading K f a d) (p : 0 < d) :
    ∃ n, ∀ x ∈ K, ∀ y ∈ K, Forward x y → f (shrink n x) < f (shrink n y) := by
  by_contra! bad
  choose x hx y hy u r using bad
  obtain ⟨n,t⟩ := ((h.slope x y hx hy u).eventually_const_lt p).exists
  exact (not_lt.mpr (r n)) (sub_pos.mp ((div_pos_iff_of_pos_right (scale_pos _ (u n))).mp t))

theorem up_interval (k : Attractor K) (h : Leading K f a d) (p : 0 < d)
    {L : ℝ} (l : 0 < L) (bnd : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y) :
    ∃ u v, u < v ∧ Set.Icc u v ⊆ f '' K := by
  obtain ⟨n,inc⟩ := increases h p
  have r : Reading K (f ∘ shrink n) L := by
    refine ⟨l,?_,inc⟩
    exact fun x hx y hy => (bnd _ (k.shrinks n hx) _ (k.shrinks n hy)).trans
      (mul_le_mul_of_nonneg_left (shrink_dist n x y) l.le)
  rcases r.order k with ⟨p₁,p₂,p₃⟩
  refine ⟨_,_,p₁.trans (p₂.trans p₃),?_⟩
  rw [← r.interval k]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,k.shrinks n hx,rfl⟩

theorem interval (k : Attractor K) (h : Leading K f a d) (p : d ≠ 0)
    {L : ℝ} (l : 0 < L) (bnd : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y) :
    ∃ u v, u < v ∧ Set.Icc u v ⊆ f '' K := by
  rcases lt_or_gt_of_ne p with u | u
  · obtain ⟨a,b,q,v⟩ := h.neg.up_interval k (neg_pos.mpr u) l
      (fun x hx y hy => by
        rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
        exact bnd x hx y hy)
    refine ⟨-b,-a,neg_lt_neg q,?_⟩
    intro t ht
    have w : -t ∈ Set.Icc a b := by
      rcases ht with ⟨r,s⟩
      constructor <;> linarith
    obtain ⟨x,hx,e⟩ := v w
    exact ⟨x,hx,neg_injective e⟩
  · exact h.up_interval k u l bnd

end Leading
end Critical.Cantor
