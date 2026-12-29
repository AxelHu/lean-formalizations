import NearbyContinuous

/-! The root is unique on the full interval (0,1/3], with a
uniform strict lower bound. The proof uses monotonicity of the
exponent, not estimates on its derivative. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {p q : ℝ}

def Balance (z : Params) (p : ℝ) := Range p ∧ exponent z p = -ent p

theorem Small.strict (h : Small z) (a : Range p) (b : Range q) (lt : p < q) :
    ent p + exponent z p < ent q + exponent z q :=
  add_lt_add_of_lt_of_le (entropy_strict a b lt) (h.exponent_mono a b lt.le)

theorem Small.unique (h : Small z) (a : Balance z p) (b : Balance z q) : p = q := by
  rcases lt_trichotomy p q with e|e|e
  · linarith only [a.2,b.2,h.strict a.1 b.1 e]
  · exact e
  linarith only [a.2,b.2,h.strict b.1 a.1 e]

theorem upper_endpoint : -ent (1/3)-log (59/100) < 0 := by
  have a := log_lt_log (show 0 < (1-(1:ℝ)/3)^2*(1/3) by norm_num)
    (show (1-(1:ℝ)/3)^2*(1/3) < (59/100)^3 by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold ent
  linarith

theorem Small.root (h : Small z) :
    ∃ p : ℝ, 1/8 < p ∧ p < 1/3 ∧ Balance z p ∧ ∀ q : ℝ, Balance z q ↔ q = p := by
  have c : ContinuousOn ent bracket := by
    have b : ContinuousOn (fun q : ℝ => 1-q) bracket := continuousOn_const.sub continuousOn_id
    exact ((b.mul (b.log fun _ h => (in_range h).left.ne')).add
      (continuousOn_id.mul (continuousOn_id.log fun _ h => (in_range h).1.ne'))).neg
  have low : ent (1/8) + exponent z (1/8) < 0 := by
    linarith only [lower_sign,(h.range (by norm_num [Range] : Range (1/8))).2]
  have high : 0 < ent (1/3) + exponent z (1/3) := by
    linarith only [upper_endpoint,(h.range (by norm_num [Range] : Range (1/3))).1]
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/8 ≤ 1/3)
    (c.add h.parameter_cont) (show (0:ℝ) ∈ _ from ⟨low.le,high.le⟩)
  change ent p + exponent z p = 0 at e
  have a : Balance z p := ⟨in_range hp,by linarith only [e]⟩
  refine ⟨p,hp.1.lt_of_ne ?_,hp.2.lt_of_ne ?_,a,fun q =>
    ⟨fun b => h.unique b a,fun eq => eq.symm ▸ a⟩⟩
  · intro eq
    rw [← eq] at e
    exact low.ne e
  intro eq
  rw [eq] at e
  exact high.ne' e

theorem Small.centered (h : Small z) (a : Balance z p) (n : ℕ) :
    0 ≤ -(n:ℝ) * ent p - expected z p n ∧
    -(n:ℝ) * ent p - expected z p n ≤ log 3 := by
  have t := (h.rate a.1).2 n
  rw [a.2] at t
  constructor <;> linarith only [t]

end Critical.Cantor.Near
end
