import WalkSpread
import WindowStep
import Mathlib.Algebra.Order.Floor.Ring

/-! One block of order R², with constants independent of R. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

structure Parameters (a V : ℝ) where
  K : ℝ
  H : ℝ
  C : ℝ
  width : 1 ≤ K
  time : 0 < H
  positive : 1 ≤ C
  long : 32*K ≤ H*a
  wide : 2*(H+1)*V ≤ K^2
  upper : (H+1)*V ≤ C

def choose (ha : 0 < a) (hv : 0 < V) : Parameters a V := by
  let K := 1+2*V+64*V/a
  let H := 32*K/a
  have k : 1 ≤ K := by
    unfold K
    linarith [show 0 < 64*V/a by positivity]
  have kp : 0 < K := by linarith
  have hp : 0 < H := by unfold H; positivity
  refine ⟨K,H,1+(H+1)*V,k,hp,?_,?_,?_,?_⟩
  · linarith [show 0 < (H+1)*V by positivity]
  · exact le_of_eq (div_mul_cancel₀ _ ha.ne').symm
  · have e : K^2 = K + K*(2*V) + 2*H*V := by
      calc
        _ = K * (1+2*V+64*V/a) := sq K
        _ = _ := by unfold H; ring
    linarith only [e,kp,mul_le_mul_of_nonneg_right k hv.le]
  · linarith

theorem duration {H : ℝ} (hp : 0 < H) (r : 1 ≤ R) :
    H*R^2 ≤ (⌈H*R^2⌉₊:ℝ) ∧ (⌈H*R^2⌉₊:ℝ) ≤ (H+1)*R^2 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h : 0 ≤ H*R^2 := by positivity
  nlinarith only [Nat.ceil_lt_add_one h, r]

namespace Walk
variable (p : Walk μ X a V L)
include p

theorem block (s : Parameters a V) (ha : 0 < a) (hv : 0 < V)
    (l : 0 ≤ L) (r : 1 ≤ R) (b : L ≤ R)
    (i h : ℕ) (t : s.H*R^2 ≤ h) (u : (h:ℝ) ≤ (s.H+1)*R^2) :
    Jump μ (p.past i) (diff X i h) s.C R := by
  refine ⟨p.sub i,p.measurable i h,p.squared i h,p.integrable i h,p.orth i h,?_,?_⟩
  · intro S hs
    have k : 0 < s.K := by linarith only [s.width]
    have rp : 0 < R := by linarith
    have e : L ≤ s.K*R := b.trans (le_mul_of_one_le_left rp.le s.width)
    have w : 2*(h:ℝ)*V ≤ (s.K*R)^2 := by
      linarith only [mul_le_mul_of_nonneg_right u hv.le,
        mul_le_mul_of_nonneg_right s.wide (sq_nonneg R)]
    have z := p.spread i h hs ha hv l (mul_pos k rp) e w
    apply le_of_mul_le_mul_left _ (show 0 < 4*(s.K*R) by positivity)
    have long : 4*(s.K*R)*(4*R) ≤ h*(a/2) := by
      linarith only [mul_le_mul_of_nonneg_right s.long (sq_nonneg R),
        mul_le_mul_of_nonneg_right t ha.le]
    linarith only [z,mul_le_mul_of_nonneg_right long
      (measureReal_nonneg (μ := μ) (s := S))]
  · intro S hs
    refine (p.variance i h hs).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    linarith only [mul_le_mul_of_nonneg_right u hv.le,
      mul_le_mul_of_nonneg_right s.upper (sq_nonneg R)]

theorem step (s : Parameters a V) (ha : 0 < a) (hv : 0 < V)
    (l : 0 ≤ L) (r : 1 ≤ R) (b : L ≤ R)
    (i h : ℕ) (t : s.H*R^2 ≤ h) (u : (h:ℝ) ≤ (s.H+1)*R^2)
    {q : ℝ} (q₀ : 0 ≤ q) (old : Cover μ (X i) (8*s.C*R) q) :
    Cover μ (X (i+h)) R (factor s.C*q) := by
  intro y
  have j := p.block s ha hv l r b i h t u
  have m : Measurable[p.past i] (fun x => X i x-y) := (p.seen i).sub_const y
  have eq : hit (diff X i h) (fun x => X i x-y) R = {x | |X (i+h) x-y| ≤ R} := by
    ext x
    simp only [hit, mem_setOf_eq, diff, Pi.sub_apply, sub_add_sub_cancel]
  rw [← eq]
  exact j.contract m s.positive (by linarith) rfl (old.translate y) q₀

end Walk
end FlagRecovery.SmallBall
