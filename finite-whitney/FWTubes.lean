import FWDepth

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X] {A D : Set X} {F : X → ℝ}
   {k c s₀ s m : ℝ} {a : X}

def Tube (A : Set X) (s : ℝ) (z : X) : Prop :=
  ∃ b ∈ A, dist z b < exp (-s)

/-- One local comparison for a nonnegative depth function F. In the
application F is the negative of a truncated plurisubharmonic function.
The comparison is required on all eligible subballs of the domain. -/
def Compares (A D : Set X) (F : X → ℝ) (k c s₀ : ℝ) : Prop :=
  ∀ s ≥ s₀, ∀ a ∈ A, (∀ z, dist z a < exp (-(s/k)) → z ∈ D) →
    ∀ m > 0, (∀ z, dist z a < exp (-(s/k)) → Tube A (2*s) z → m ≤ F z) →
      ∀ z, dist z a < exp (-s) → c*m ≤ F z

lemma half_radius (s k : ℝ) :
    exp (-(2*s/k)) = exp (-(s/k))^2 := by
  rw [sq,← Real.exp_add]
  congr 1
  ring

lemma radius_nested (hs : 0 ≤ s) (hk : 1 ≤ k) :
    exp (-s) ≤ exp (-(s/k)) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_self hs hk))

/-- Uniform drift bound. The anchor at depth 2s need not be a nearest
point in A. The two radii of the change of anchor both enter. -/
theorem drift_ball (hs : 0 ≤ s) (hk : 1 ≤ k) (hr : exp (-(s/k)) ≤ 1/2)
    {x b y : X} (hx : dist x a < exp (-(s/k))) (hb : dist x b < exp (-(2*s)))
    (hy : dist y b < 4 * exp (-(2*s/k))) :
    dist y a < 4 * exp (-(s/k)) := by
  have h := radius_nested (show 0 ≤ 2*s by linarith) hk
  rw [half_radius] at h hy
  have hp := exp_pos (-(s/k))
  linarith [dist_triangle y b a,dist_triangle b x a,dist_comm b x,
    show exp (-(s/k))^2 ≤ (1/2)*exp (-(s/k)) by nlinarith]

theorem iterate_tubes (h : Compares A D F k c s₀) (hk : 1 ≤ k) (hc : 0 < c)
    (hm : 0 < m) (j : ℕ) (hs₀ : s₀ ≤ s) (hs : 0 ≤ s) (hr : exp (-(s/k)) ≤ 1/2)
    (ha : a ∈ A) (hd : ∀ z, dist z a < 4 * exp (-(s/k)) → z ∈ D)
    (ht : ∀ z ∈ D, Tube A (2^j*s) z → m ≤ F z) :
    ∀ z, dist z a < exp (-s) → c^j*m ≤ F z := by
  induction j generalizing s a with
  | zero =>
    intro z hz
    rw [pow_zero,one_mul]
    rw [pow_zero,one_mul] at ht
    exact ht z (hd z (by linarith [radius_nested hs hk,exp_pos (-(s/k))])) ⟨a,ha,hz⟩
  | succ j ih =>
    have hd' (z) (hz : dist z a < exp (-(s/k))) : z ∈ D :=
      hd z (by linarith [exp_pos (-(s/k))])
    have hh (x) (hx : dist x a < exp (-(s/k))) (hT : Tube A (2*s) x) :
        c^j*m ≤ F x := by
      obtain ⟨b,hb,hxb⟩ := hT
      have hr' : exp (-(2*s/k)) ≤ 1/2 := by
        rw [half_radius]
        nlinarith [exp_pos (-(s/k))]
      rw [pow_succ,mul_assoc] at ht
      exact ih (by linarith) (by positivity) hr' hb
        (fun y hy => hd y (drift_ball hs hk hr hx hxb hy)) ht x hxb
    rw [pow_succ' c,mul_assoc c]
    exact h s hs₀ a ha hd' (c^j*m) (by positivity) hh

end FiniteWhitney
