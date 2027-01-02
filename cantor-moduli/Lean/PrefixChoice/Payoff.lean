module
public import CantorModuli.Prepaid

/-!
# Terminal payments on a balanced allocation

Every expectation below is a finite rational average on the actual
children. The unit a equals the reciprocal of lambda at the start.
-/

@[expose] public section
namespace CantorModuli.Swing

def run (p : List Rule) (a : ℚ) (x : ℕ) (f : ℚ → ℚ) : ℚ :=
  best (fun y => f (finish p a*y)) p x

def ramp (s t z : ℚ) : ℚ := max (t+s*z) 0

variable {d : Rule} {p r : List Rule} {f g : ℚ → ℚ}
  {a s t w : ℚ} {x : ℕ}

@[simp] theorem run_nil : run [] a x f = f (a*x) := rfl

theorem run_cons : run (d::p) a x f =
    d.mean (fun i => run p (d.unit a) (d.split x i) f) := rfl

@[simp] theorem run_zero (p : List Rule) (a : ℚ) (f : ℚ → ℚ) :
    run p a 0 f = f 0 := by
  induction p generalizing a with
  | nil => simp
  | cons d p ih => simp only [run_cons, Rule.split_zero, ih, d.mean_const]

theorem run_mono (p : List Rule) (a : ℚ) (x : ℕ)
    (h : ∀ z, f z ≤ g z) : run p a x f ≤ run p a x g := by
  induction p generalizing a x with
  | nil => exact h _
  | cons d p ih => exact d.mean_mono fun _ _ => ih _ _

theorem run_const (p : List Rule) (a : ℚ) (x : ℕ) (c : ℚ) :
    run p a x (fun _ => c) = c := by
  induction p generalizing a x with
  | nil => rfl
  | cons d p ih => simp only [run_cons, ih, d.mean_const]

theorem run_linear (p : List Rule) (a : ℚ) (x : ℕ) (s t : ℚ) :
    run p a x (fun z => t+s*z) = t+s*(a*x) := by
  induction p generalizing a x with
  | nil => rfl
  | cons d p ih =>
    simp only [run_cons, ih]
    change d.mean (fun i => t+s*d.value a x i) = _
    rw [d.mean_add,d.mean_const,d.mean_mul,d.mean_value]

theorem run_mul (p : List Rule) (a : ℚ) (x : ℕ) (s : ℚ) (f : ℚ → ℚ) :
    run p a x (fun z => s*f z) = s*run p a x f := by
  induction p generalizing a x with
  | nil => rfl
  | cons d p ih =>
    rw [run_cons,run_cons,← d.mean_mul]
    exact d.mean_eq fun _ => ih _ _

theorem run_nonneg (p : List Rule) (a : ℚ) (x : ℕ) (h : ∀ z, 0 ≤ f z) :
    0 ≤ run p a x f := by
  simpa only [run_const] using run_mono (f := fun _ => 0) p a x h

theorem run_ramp (p : List Rule) (a : ℚ) (x : ℕ) (s t : ℚ) :
    ramp s t (a*x) ≤ run p a x (ramp s t) := by
  apply max_le
  · rw [← run_linear p a x s t]
    exact run_mono p a x (fun _ => le_max_left _ _)
  exact run_nonneg p a x (fun _ => le_max_right _ _)

theorem run_bind (p r : List Rule) (a : ℚ) (x : ℕ) (c : ℚ) (f g : ℚ → ℚ)
    (h : ∀ y : ℕ, f (finish p a*y) ≤ c*run r (finish p a) y g) :
    run p a x f ≤ c*run (p++r) a x g := by
  induction p generalizing a x with
  | nil => exact h x
  | cons d p ih =>
    rw [List.cons_append,run_cons,run_cons,← d.mean_mul]
    exact d.mean_mono fun _ _ => ih _ _ h

theorem ramp_neg_concave (s t a : ℚ) :
    Concave (fun y : ℕ => -ramp s t (a*y)) := by
  intro x
  unfold ramp
  rcases le_total 0 (t+s*(a*x)) with hi | lo
  · refine ⟨-(s*a),fun y => ?_⟩
    simp only [max_eq_left hi]
    linarith only [le_max_left (t+s*(a*y)) 0]
  refine ⟨0,fun y => ?_⟩
  simp only [max_eq_right lo]
  linarith only [le_max_right (t+s*(a*y)) 0]

theorem best_neg (reward : ℕ → ℚ) (p : List Rule) (x : ℕ) :
    best (fun y => -reward y) p x = -best reward p x := by
  induction p generalizing x with
  | nil => rfl
  | cons d p ih =>
    simp only [best,Rule.step,ih,Rule.mean,Finset.sum_neg_distrib,neg_div]

theorem neg_attains {rwd : ℕ → ℚ} (h : Attains rwd p x w) :
    Attains (fun y => -rwd y) p x (-w) := by
  induction h with
  | last _ => exact .last _
  | @next ps b z count val hc _ ih =>
    have e : -b.mean val = b.mean (fun i => -val i) := by
      simp [Rule.mean,neg_div]
    rw [e]
    exact .next hc ih

theorem ramp_le (h : Attains (fun y => ramp s t (finish p a*y)) p x w) :
    run p a x (ramp s t) ≤ w := by
  have k := (neg_attains h).le_best (ramp_neg_concave s t (finish p a))
  rw [best_neg] at k
  exact neg_le_neg_iff.mp k

end CantorModuli.Swing
