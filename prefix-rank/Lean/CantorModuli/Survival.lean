module
public import CantorModuli.Moments

/-!
# Survival inequalities without a stopping-time axiom

Use the finite tree of actual choices and two quadratic identities.
The lower bound needs no arithmetic condition. The upper bound charges
the steps of each positive path until its normalized height exceeds D.
-/

@[expose] public section
namespace CantorModuli

def energy : List Rule → ℚ → ℚ
  | [], _ => 0
  | d::rs, a => d.unit a ^ 2 + energy rs (d.unit a)

theorem energy_nonneg (rs : List Rule) (a : ℚ) : 0 ≤ energy rs a := by
  induction rs generalizing a with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (sq_nonneg _) (ih _)

theorem chebyshev (rs : List Rule) (t : ℚ) {a : ℚ} (ha : 0 < a) (x : ℕ) :
    (1-best occupied rs x)*t^2 ≤ (a*x-t)^2 + energy rs a := by
  induction rs generalizing x a with
  | nil =>
    by_cases h : x = 0
    · simp [h, energy]
    simp only [best, occupied, ite_eq_right h, sub_self,zero_mul,energy,add_zero]
    exact sq_nonneg _
  | cons d rs ih =>
    have hn := d.mean_mono (f := fun i =>
      (1-best occupied rs (d.split x i))*t^2)
      (g := fun i => (d.value a x i - t)^2 + energy rs (d.unit a))
      (fun i _ => ih (d.unit_pos ha) (d.split x i))
    have e (i : ℕ) : (1-best occupied rs (d.split x i))*t^2 =
        t^2 - t^2*best occupied rs (d.split x i) := by ring
    rw [d.mean_eq e, d.mean_sub, d.mean_const, d.mean_mul, d.mean_add,
      d.mean_square, d.mean_const] at hn
    simp only [best,Rule.step,energy]
    linarith only [hn, d.mean_variance ha x]

theorem survives_large (rs : List Rule) {a D : ℚ} (ha : 0 < a) (hd : 0 < D)
    (x : ℕ) (h : D ≤ a*x) (b : 2*energy rs a ≤ D^2) :
    1 ≤ 2 * best occupied rs x := by
  have hc := chebyshev rs (a*x) ha x
  rw [sub_self,zero_pow (by decide : 2 ≠ 0), zero_add] at hc
  have hp := hd.trans_le h
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  have hl : D^2 ≤ (a*x)^2 := pow_le_pow_left₀ hd.le h 2
  linarith only [hc,hl,b]

theorem step_le {a D : ℚ} {d : Rule} {rs : List Rule}
    (hd : 0 < D) (b : 2*energy (d::rs) a ≤ D^2) : d.unit a ≤ D := by
  rw [energy] at b
  nlinarith only [b, hd, energy_nonneg rs (d.unit a), sq_nonneg (d.unit a)]

/-- At the root take a=1 and D comparable to the square root of the
total energy plus one. -/
theorem survival_lower (rs : List Rule) {a D : ℚ} (ha : 0 < a) (hd : 0 < D)
    (x : ℕ) (h : a*x ≤ 2*D) (b : 2*energy rs a ≤ D^2) :
    a*x ≤ 4*D*best occupied rs x := by
  induction rs generalizing a x with
  | nil =>
    by_cases he : x = 0
    · simp [he]
    simp only [best,occupied,ite_eq_right he]
    linarith only [hd,h]
  | cons d rs ih =>
    rcases le_total D (a*x) with hi | lo
    · have he := survives_large _ ha hd x hi b
      linarith only [h,mul_le_mul_of_nonneg_left he hd.le]
    have hs := step_le hd b
    rw [energy] at b
    have tail : 2*energy rs (d.unit a) ≤ D^2 := by
      linarith only [b, sq_nonneg (d.unit a)]
    have hc := d.mean_mono (f := d.value a x)
      (g := fun i => 4*D*best occupied rs (d.split x i))
      (fun i _ => ih (d.unit_pos ha) _ (show d.value a x i ≤ 2*D by
        linarith only [hs,lo,(d.value_bounds ha x i).2]) tail)
    rw [d.mean_value,d.mean_mul] at hc
    exact hc

/-- On every path finishing positive and never crossing D, the sum
of the squares of the actual normalized steps is at least v. -/
def Spend (D : ℚ) : List Rule → ℚ → ℕ → ℚ → Prop
  | [], a, x, v => D < a*x ∨ x = 0 ∨ v ≤ 0
  | d::rs, a, x, v => D < a*x ∨ x = 0 ∨ ∀ i < d.dst,
      Spend D rs (d.unit a) (d.split x i) (v-(d.value a x i-a*x)^2)

theorem mean_levy (d : Rule) (x : ℕ) (f : ℕ → ℚ)
    (hf : ∀ i, f i ≤ 1) (a v : ℚ) :
    v * d.mean f + (a*x)^2 ≤ d.mean (fun i =>
      (v-(d.value a x i-a*x)^2)*f i+(d.value a x i)^2) := by
  have h := d.mean_mono (f := fun i =>
      v*f i + (d.value a x i)^2 - (d.value a x i-a*x)^2)
    (g := fun i => (v-(d.value a x i-a*x)^2)*f i+(d.value a x i)^2)
    (fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hf i) (sq_nonneg (d.value a x i-a*x))])
  rw [d.mean_sub, d.mean_add, d.mean_mul] at h
  have eq := d.mean_square a 0 x
  simp only [sub_zero] at eq
  rw [eq] at h
  linarith only [h]

theorem crossing_bound (rs : List Rule) {a D v : ℚ}
    (x : ℕ) (hx : a*x ≤ 2*D) (hv : v ≤ D^2) (top : D < a*x) :
    v * best occupied rs x + (a*x)^2 ≤ 3*D*(a*x) := by
  have h₁ := mul_le_mul_of_nonneg_right hv (best_nonneg rs x)
  have h₂ := mul_le_mul_of_nonneg_left (best_le_one rs x) (sq_nonneg D)
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr top.le),
    sq_nonneg D]

theorem upper_aux (rs : List Rule) {a D v : ℚ} (ha : 0 < a) (hd : 0 < D)
    (x : ℕ) (hx : a*x ≤ 2*D) (hv : v ≤ D^2) (b : 2*energy rs a ≤ D^2)
    (p : Spend D rs a x v) :
    v * best occupied rs x + (a*x)^2 ≤ 3*D*(a*x) := by
  induction rs generalizing a x v with
  | nil =>
    rcases p with top | hz | low
    · exact crossing_bound _ _ hx hv top
    · simp [hz]
    · have h₁ := mul_nonneg ha.le (by exact_mod_cast Nat.zero_le x : (0:ℚ) ≤ x)
      linarith only [mul_le_mul_of_nonneg_right low (best_nonneg [] x),
        mul_le_mul_of_nonneg_right hx h₁,mul_nonneg hd.le h₁]
  | cons d rs ih =>
    rcases p with top | hz | sub
    · exact crossing_bound _ _ hx hv top
    · simp [hz]
    · by_cases ht : D < a*x
      · exact crossing_bound _ _ hx hv ht
      have hs := step_le hd b
      rw [energy] at b
      have tail : 2*energy rs (d.unit a) ≤ D^2 := by linarith only [b,sq_nonneg (d.unit a)]
      refine (mean_levy d x (fun i => best occupied rs (d.split x i))
        (fun _ => best_le_one _ _) a v).trans ?_
      have eq : 3*D*(a*x) = d.mean (fun i => 3*D*d.value a x i) := by
        rw [d.mean_mul,d.mean_value]
      rw [eq]
      apply d.mean_mono
      intro i hi
      exact ih (d.unit_pos ha) _
        (show d.value a x i ≤ 2*D from by
          linarith only [hs,ht,(d.value_bounds ha x i).2])
        ((sub_le_self _ (sq_nonneg _)).trans hv) tail (sub i hi)

end CantorModuli
