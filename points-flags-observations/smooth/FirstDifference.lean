import CommonCubes
import EveryShell

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace PairTest
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {η : Measure X} {μ : Measure Ω} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {d b a : ℝ} (P : PairTest Ω X) (W : Depth)

def Spreads (μ : Measure Ω) (b a : ℝ) (x : X) (S : CommonCubes η d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ k < m, ∀ y ∈ S.shell k,
    P.collision μ m x y ≤ Real.exp (ε*m - b*((m : ℝ) - (k+1 : ℕ)) -
      a * max ((m : ℝ) - W.w (k+1)) 0)

/- Truncate at m instead of the random depth.  Even a very deep
last common cube needs no further division at that scale. -/
theorem pair_estimate {x : X} {S : CommonCubes η d}
    (ha : 0 ≤ a) (h : P.Spreads W μ b a x S)
    {ε : ℝ} (he : 0 < ε) (hb : ε < d-b) :
    ∀ᶠ m : ℕ in atTop, (∫ w, P.mass η m w x ∂μ) ≤
      Real.exp (ε*m) * W.bill (d-ε) b a m := by
  have hd : b ≤ d - ε := by linarith
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [h _ hδ, S.small _ he, S.uniform_small he hδ,
    W.pay_total (d := d-ε) (b := b) (a := a) he] with m hm hs hu ht
  let K := Real.exp ((ε/3)*m + (ε/3)*m) * W.bill (d-ε) b a m
  have hf := P.integrable_collision η μ m x
  rw [P.first_moment η μ, S.split hf]
  have htail : (∫ y in S.Q m, P.collision μ m x y ∂η) ≤ K := by
    refine (setIntegral_mono_on hf.integrableOn (integrable_const (1 : ℝ))
      (S.measurable _) (fun _ _ => measureReal_le_one)).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    refine (hs.trans (W.pay_last hd a m)).trans ?_
    exact le_mul_of_one_le_left ((Real.exp_pos _).le.trans (W.pay_tail _ _ _ _))
      (Real.one_le_exp_iff.mpr (by positivity))
  have h₁ (k : ℕ) (hk : k ∈ Finset.range m) :
      (∫ y in S.shell k, P.collision μ m x y ∂η) ≤ K := by
    have hk' := Finset.mem_range.mp hk
    refine (S.shell_bound hf (Real.exp_pos _).le k (hm k hk')).trans ?_
    refine (mul_le_mul_of_nonneg_right (hu k hk'.le) (Real.exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.pay_shell hd ha m k)
      (Real.exp_pos ((ε/3)*m + (ε/3)*m)).le)
    rw [← Real.exp_add,← Real.exp_add]
    apply le_of_eq
    apply congrArg Real.exp
    unfold Depth.price
    push_cast
    ring
  refine (add_le_add htail (Finset.sum_le_sum (g := fun _ => K) h₁)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← one_add_mul]
  exact ht
end PairTest
end FlagRecovery.Smooth
