import FiniteJump
import Mathlib.Data.Finset.Max

/-! A perturbation of the weights of three atoms. It moves the
mean with speed one and preserves the variance to first order.
At finite displacement t it reduces the variance by t². -/

noncomputable section
namespace FlagRecovery.Hinge
open Finset

variable {S : Finset ℝ} {p : ℝ → ℝ}

def change (a b c P Q y : ℝ) :=
  (if b = y then P else 0) + (if c = y then Q else 0) -
  (if a = y then P+Q else 0)

theorem acting {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (P Q : ℝ) (f : ℝ → ℝ) :
    avg S (change a b c P Q) f = P*(f b-f a)+Q*(f c-f a) := by
  simp only [avg,change,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq,if_pos ha,if_pos hb,if_pos hc]
  ring

structure Direction (S : Finset ℝ) (d : ℝ → ℝ) (x : ℝ) : Prop where
  mass : ∑ y ∈ S, d y = 0
  first : avg S d id = 1
  second : avg S d sq = 2*x

theorem three (x : ℝ) {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : b ≠ a) (ac : c ≠ a) (bc : c ≠ b) :
    ∃ d, Direction S d x := by
  let P := (a+c-2*x)/((c-b)*(b-a))
  let Q := (2*x-a-b)/((c-b)*(c-a))
  refine ⟨change a b c P Q, ⟨?_,?_,?_⟩⟩
  · simpa only [avg,mul_one,sub_self,mul_zero,add_zero]
      using acting ha hb hc P Q (fun _ => 1)
  · rw [acting ha hb hc]
    have h := sub_ne_zero.mpr ab
    have j := sub_ne_zero.mpr ac
    have k := sub_ne_zero.mpr bc
    dsimp only [P,Q,id]
    field_simp
    ring
  rw [acting ha hb hc]
  have h := sub_ne_zero.mpr ab
  have j := sub_ne_zero.mpr ac
  have k := sub_ne_zero.mpr bc
  dsimp only [P,Q,sq]
  field_simp
  ring

theorem alternative (x : ℝ) (S : Finset ℝ) :
    (∃ a b, ∀ y ∈ S, y = a ∨ y = b) ∨ (∃ d, Direction S d x) := by
  by_cases only : ∃ a b, ∀ y ∈ S, y = a ∨ y = b
  · exact Or.inl only
  right
  push Not at only
  obtain ⟨a,ha,_,_⟩ := only 0 0
  obtain ⟨b,hb,ab,_⟩ := only a a
  obtain ⟨c,hc,ac,bc⟩ := only a b
  exact three x ha hb hc ab ac bc

variable {d : ℝ → ℝ}

theorem line (law : Law S p) (step : Direction S d (avg S p id)) (t : ℝ)
    (ok : ∀ y ∈ S, 0 ≤ p y + t*d y) :
    let q := fun y => p y + t*d y
    Law S q ∧ avg S q id = avg S p id + t ∧ spread S q = spread S p - t^2 := by
  dsimp only
  refine ⟨⟨ok,?_⟩,?_,?_⟩
  · simp only [sum_add_distrib,← Finset.mul_sum,law.total,step.mass,mul_zero,add_zero]
  · rw [avg_shift,step.first,mul_one]
  rw [spread,avg_shift,avg_shift,step.first,step.second,spread]
  ring

/-- Continue until a weight vanishes or the specified displacement is
reached. A vanishing weight at the beginning is allowed. -/
theorem until_boundary (law : Law S p) (d : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ b ∧ (∀ y ∈ S, 0 ≤ p y + t*d y) ∧
      (t = b ∨ ∃ y ∈ S, p y + t*d y = 0) := by
  let T := S.filter fun y => d y < 0
  by_cases h : T.Nonempty
  · obtain ⟨i,hi,best⟩ := exists_min_image T (fun j => p j/(-d j)) h
    obtain ⟨m,u⟩ := mem_filter.mp hi
    let a := p i / (-d i)
    have pos : 0 < -d i := neg_pos.mpr u
    refine ⟨min b a,le_min hb (div_nonneg (law.pos i m) pos.le),min_le_left _ _,?_,?_⟩
    · intro y hy
      by_cases low : d y < 0
      · have k := (min_le_right b a).trans (best y (mem_filter.mpr ⟨hy,low⟩))
        linarith only [(le_div_iff₀ (neg_pos.mpr low)).mp k]
      exact add_nonneg (law.pos y hy) (mul_nonneg
        (le_min hb (div_nonneg (law.pos i m) pos.le)) (not_lt.mp low))
    rcases le_total b a with ba|ab
    · exact Or.inl (min_eq_left ba)
    refine Or.inr ⟨i,m,?_⟩
    rw [min_eq_right ab]
    have e : a*(-d i) = p i := div_mul_cancel₀ _ pos.ne'
    linarith only [e]
  refine ⟨b,hb,le_rfl,?_,Or.inl rfl⟩
  intro y hy
  have k : 0 ≤ d y := not_lt.mp (fun u => h ⟨y,mem_filter.mpr ⟨hy,u⟩⟩)
  exact add_nonneg (law.pos _ hy) (mul_nonneg hb k)

end FlagRecovery.Hinge
