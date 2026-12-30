import DirectedFee
import Mathlib.Tactic.Positivity

/-!
The additional precision for an unmarked step is an affine decreasing
function of its price. This gives a strict gain for the product of any
two nonfree steps, even when other steps point upwards.
-/
noncomputable section
namespace FlagRecovery.Hidden

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {F : Hidden ι}
open scoped Classical

structure Window (F : Hidden ι) where
  src : ι
  dst : ι
  scale : ℝ
  extra : ℝ
  gain : ℝ
  sp : 0 ≤ scale
  gp : 0 < gain
  large : gain ≤ extra
  active : 0 < F.price src dst
  long : extra ≤ scale * F.price src dst
  separate : ∀ x y, F.price x y < F.price src dst →
    scale * F.price x y + extra ≤ scale * F.price src dst

namespace Window

variable (W : Window F)

def marked (x y : ι) := F.H x W.src ∧ F.H W.dst y ∧
    F.price x y = F.price W.src W.dst

def bonus (x y : ι) :=
  if F.H x y then 0 else if W.marked x y then W.gain else W.extra

def depth (x y : ι) := W.scale * F.price x y + W.bonus x y

theorem marked_not_free {x y : ι} (m : W.marked x y) : ¬F.H x y := by
  intro h
  exact (ne_of_gt W.active) (m.2.2.symm.trans (F.free h))

theorem marked_depth {x y : ι} (m : W.marked x y) :
    W.depth x y = W.scale * F.price W.src W.dst + W.gain := by
  rw [depth, bonus, if_neg (W.marked_not_free m), if_pos m, m.2.2]

theorem free_depth {x y : ι} (h : F.H x y) : W.depth x y = 0 := by
  rw [depth, F.free h, mul_zero, bonus, if_pos h, zero_add]

theorem cap (x y : ι) :
    W.depth x y ≤ W.scale * F.price x y + W.extra := by
  unfold depth bonus
  split
  · exact add_le_add le_rfl (le_trans W.gp.le W.large)
  split
  · exact add_le_add le_rfl W.large
  · exact le_rfl

theorem lower {x y : ι} (h : ¬F.H x y) :
    W.scale * F.price x y + W.gain ≤ W.depth x y := by
  unfold depth bonus
  rw [if_neg h]
  split
  · exact le_rfl
  · exact add_le_add le_rfl W.large

theorem extend {x y a b : ι} (ax : F.H a x) (yb : F.H y b) :
    W.depth a b ≤ W.depth x y := by
  by_cases h : F.H x y
  · rw [W.free_depth h, W.free_depth (F.trans (F.trans ax h) yb)]
  have mq := F.extend ax yb
  by_cases m : W.marked x y
  · rw [W.marked_depth m]
    have sub := mq.trans_eq m.2.2
    rcases sub.eq_or_lt with eq | lt
    · have mm : W.marked a b := ⟨F.trans ax m.1, F.trans m.2.1 yb, eq⟩
      exact le_of_eq (W.marked_depth mm)
    · exact (W.cap a b).trans ((W.separate a b lt).trans
        (le_add_of_nonneg_right W.gp.le))
  · refine (W.cap a b).trans ?_
    conv_rhs => unfold depth bonus; rw [if_neg h, if_neg m]
    exact add_le_add (mul_le_mul_of_nonneg_left mq W.sp) le_rfl

theorem strict {x y z : ι} (xy : ¬F.H x y) (yz : ¬F.H y z) :
    W.depth x z + W.gain ≤ W.depth x y + W.depth y z := by
  have upper := W.cap x z
  have low := W.lower xy
  have high := W.lower yz
  have tri := mul_le_mul_of_nonneg_left (F.triangle x y z) W.sp
  rw [mul_add] at tri
  by_cases m : W.marked x y
  · by_cases n : W.marked y z
    · have short := mul_le_mul_of_nonneg_left (F.extend m.1 n.2.1) W.sp
      rw [W.marked_depth m, W.marked_depth n]
      linarith only [upper, short, W.long, W.gp]
    · have ex : W.depth y z = W.scale * F.price y z + W.extra := by
        rw [depth, bonus, if_neg yz, if_neg n]
      linarith only [upper, low, tri, ex]
  · have ex : W.depth x y = W.scale * F.price x y + W.extra := by
      rw [depth, bonus, if_neg xy, if_neg m]
    linarith only [upper, high, tri, ex]

theorem triangle (x y z : ι) : W.depth x z ≤ W.depth x y + W.depth y z := by
  by_cases xy : F.H x y
  · rw [W.free_depth xy, zero_add]
    exact W.extend xy (F.refl z)
  by_cases yz : F.H y z
  · rw [W.free_depth yz, add_zero]
    exact W.extend (F.refl x) yz
  exact (le_add_of_nonneg_right W.gp.le).trans (W.strict xy yz)

theorem nonneg (x y : ι) : 0 ≤ W.depth x y := by
  by_cases xy : F.H x y
  · rw [W.free_depth xy]
  · exact (add_nonneg (mul_nonneg W.sp (F.price_nonneg _ _)) W.gp.le).trans (W.lower xy)

end Window
end FlagRecovery.Hidden
