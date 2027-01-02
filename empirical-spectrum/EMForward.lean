import EMReverse
import Mathlib.Data.Int.ModEq

/-! # Lifts of a small arc over one growing forward interval -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- A parent of index a is divided into T equal parts. The multiplier can
cross the circle many times, but only W+1 periods have to be distinguished. -/
def lifted (N D q u : ℕ) (z r : ℝ) (m : ℤ) : Prop :=
  0 ≤ r ∧ r < 1 ∧ |(q:ℝ) * ((u:ℝ)+r) - (z + m) * N| < (D:ℝ) / 2

def forwardArc (N D q u : ℕ) (z : ℝ) : Prop :=
  ∃ r m, lifted N D q u z r m

variable {N D T q W a u v : ℕ} {m l : ℤ} {r s z : ℝ}

theorem lift_upper (hD : 0 < D) (hT : 0 < T) (hN : N = D*T) (hq : q ≤ W*D)
    (hu : u / T = a) (hv : v / T = a)
    (hm : lifted N D q u z r m) (hl : lifted N D q v z s l) :
    (m:ℝ) - l < (W:ℝ)+1 := by
  obtain ⟨_,hr,hm'⟩ := hm
  obtain ⟨hs,_,hl'⟩ := hl
  rw [abs_lt] at hm' hl'
  have hu' : u < (a+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (by omega)
  have hv' : a*T ≤ v := by rw [← hv]; exact Nat.div_mul_le_self _ _
  have hdif : (u:ℝ)+1 ≤ (v:ℝ)+T := by
    exact_mod_cast (show u+1 ≤ v+T by rw [add_mul,one_mul] at hu'; omega)
  have hdist : (u:ℝ)+r-((v:ℝ)+s) ≤ T := by linarith
  have hx := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) q)
  have hq' : (q:ℝ)*T ≤ W*(N:ℝ) := by
    rw [hN,Nat.cast_mul,←mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right T hq
  have hd' : (D:ℝ) ≤ N := by exact_mod_cast (show D ≤ N by
    rw [hN]
    exact Nat.le_mul_of_pos_right _ hT)
  have hN' : 0 < (N:ℝ) := by rw [hN]; positivity
  apply lt_of_mul_lt_mul_right _ hN'.le
  linarith only [hm'.1, hl'.2, hx, hq', hd']

theorem part_upper (hq : D ≤ q)
    (hm : lifted N D q u z r m) (hl : lifted N D q v z s m) :
    (u:ℝ) - v < 2 := by
  obtain ⟨hr,_,hm'⟩ := hm
  obtain ⟨_,hs,hl'⟩ := hl
  rw [abs_lt] at hm' hl'
  have hq' : (D:ℝ) ≤ q := by exact_mod_cast hq
  by_contra! hn
  have h := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ (u:ℝ)+r-((v:ℝ)+s) by linarith) (Nat.cast_nonneg (α := ℝ) q)
  linarith only [hm'.2,hl'.1,h,hq']

/-- Two finite labels suffice for a child. -/
theorem child_unique (hD : 0 < D) (hT : 0 < T) (hN : N = D*T)
    (hsmall : D ≤ q) (hlarge : q ≤ W*D)
    (hu : u / T = a) (hv : v / T = a)
    (hm : lifted N D q u z r m) (hl : lifted N D q v z s l)
    (hlift : m % ((W+1:ℕ):ℤ) = l % ((W+1:ℕ):ℤ))
    (hpart : u % 2 = v % 2) : u = v := by
  have he : m - l = 0 := by
    apply small_multiple (D := W+1) (Int.modEq_iff_dvd.mp hlift.symm)
    rw [abs_lt]
    push_cast
    constructor
    · linarith only [lift_upper hD hT hN hlarge hv hu hl hm]
    · exact lift_upper hD hT hN hlarge hu hv hm hl
  obtain rfl := sub_eq_zero.mp he
  have hf : (u:ℤ) - (v:ℤ) = 0 := by
    apply small_multiple (D := 2) (Nat.modEq_iff_dvd.mp hpart.symm)
    rw [abs_lt]
    push_cast
    constructor
    · linarith only [part_upper hsmall hl hm]
    · exact part_upper hsmall hm hl
  exact_mod_cast (sub_eq_zero.mp hf)

end Empirical
