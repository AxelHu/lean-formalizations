module
public import PrefixChoice.RigidGrading

/-!
# Low and high parts under Euler differences and convolution
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R]

namespace Grading

variable (G : Grading K R I)

variable {d e : K} {f g : R}

omit [IsStrictOrderedRing K] in
theorem low_zero (d : K) : G.atMost d 0 := fun _ _ => map_zero _

omit [IsStrictOrderedRing K] in
theorem weak (h : G.atMost d f) (hd : d ≤ e) : G.atMost e f :=
  fun i hi => h i (lt_of_le_of_lt hd hi)

omit [IsStrictOrderedRing K] in
theorem low_sub (hf : G.atMost d f) (hg : G.atMost d g) : G.atMost d (f-g) := by
  intro i hi
  rw [map_sub,hf i hi,hg i hi,sub_zero]

omit [IsStrictOrderedRing K] in
theorem low_diff (hf : G.atMost d f) (a : K) : G.atMost d (G.diff a f) := by
  intro i hi
  rw [G.read_diff,hf i hi,mul_zero]

omit [IsStrictOrderedRing K] in
theorem low_op (hf : G.atMost d f) (l : List K) : G.atMost d (G.op l f) := by
  intro i hi
  rw [G.read,hf i hi,mul_zero]

omit [IsStrictOrderedRing K] in
theorem high_op (hf : G.beyond d f) (l : List K) : G.beyond d (G.op l f) := by
  intro i hi
  rw [G.read,hf i hi,mul_zero]

theorem low_prod (hf : G.atMost d f) (hg : G.atMost e g) : G.atMost (d+e) (f*g) := by
  intro i hi
  rw [G.product]
  apply sum_eq_zero
  intro p hp
  by_cases ha : d < G.wt p.1
  · rw [hf _ ha,zero_mul]
  have hb := G.split i p hp
  rw [hg p.2 (by linarith only [ha,hb,hi]),mul_zero]

theorem high_prod (g : R) (hf : G.beyond d f) : G.beyond d (g*f) := by
  intro i hi
  rw [G.product]
  apply sum_eq_zero
  intro p hp
  have hle : G.wt p.2 ≤ d := by
    have hb := G.split i p hp
    linarith only [hb,hi,G.nonneg p.1]
  rw [hf _ hle,mul_zero]

omit [IsStrictOrderedRing K] in
theorem low_add (hf : G.atMost d f) (hg : G.atMost d g) : G.atMost d (f+g) := by
  intro i hi
  rw [map_add,hf i hi,hg i hi,add_zero]

omit [IsStrictOrderedRing K] in
theorem low_deriv (hf : G.atMost d f) : G.atMost d (G.D f) := by
  intro i hi
  rw [G.diagonal,hf i hi,mul_zero]

omit [IsStrictOrderedRing K] in
theorem low_scale (hf : G.atMost d f) (n : ℕ) : G.atMost d ((n : R)*f) := by
  intro i hi
  rw [← map_natCast G.scalar n,G.scale,hf i hi,mul_zero]

omit [IsStrictOrderedRing K] in
theorem low_one : G.atMost 0 1 := by
  have hz : G.D 1 = 0 := by
    have h := G.leibniz 1 1
    rw [one_mul,mul_one,one_mul] at h
    exact (add_eq_left.mp h.symm)
  intro i hi
  exact (mul_eq_zero.mp (show G.wt i * G.coef i 1 = 0 by
    rw [← G.diagonal,hz,map_zero])).resolve_left hi.ne'

theorem low_pow (hf : G.atMost d f) (n : ℕ) : G.atMost (n*d) (f^n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using G.low_one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact G.low_prod ih hf

end Grading

end Taylor

end PrefixChoice.Rigid
