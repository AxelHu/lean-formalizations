import RenewalKernel
import Mathlib.LinearAlgebra.Pi

/-! ### RenewalGrid -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Cube

variable {q : ℕ} {ι : Type*}

/-- The jump is one less than the exponent of the inverse ratio. -/
structure Letter (q : ℕ) (ι : Type*) where
  jump : ℕ
  digit : ι → Fin q

abbrev Word (q : ℕ) (ι : Type*) := List (Letter q ι)

def ticks : Word q ι → ℕ
  | [] => 0
  | a :: w => (a.jump + 1) + ticks w

def code : Word q ι → ι → ℕ
  | [], _ => 0
  | a :: w, i => q ^ (a.jump + ticks w) * (a.digit i).val + code w i

def unit (d : ι → Fin q) : Letter q ι := ⟨0,d⟩

lemma snoc (w : Word q ι) (d : ι → Fin q) :
    ticks (w ++ [unit d]) = ticks w + 1 ∧
    ∀ i, code (w ++ [unit d]) i = (d i).val + q * code w i := by
  induction w with
  | nil => simp [unit,code,ticks]
  | cons a w ih =>
    simp only [List.cons_append,ticks,code,ih.1,ih.2]
    refine ⟨(Nat.add_assoc _ _ _).symm,fun i ↦ ?_⟩
    rw [← Nat.add_assoc a.jump, pow_succ]
    ring

/-- Every integer point of the cube of side q^n, with upper ends
excluded, occurs already using the shortest steps. -/
lemma grid (hq : 1 < q) (n : ℕ) (v : ι → ℕ) (h : ∀ i, v i < q^n) :
    ∃ w : Word q ι, w.length = n ∧ ticks w = n ∧ code w = v := by
  induction n generalizing v with
  | zero =>
    refine ⟨[],rfl,rfl,?_⟩
    funext i
    have l := h i
    rw [pow_zero] at l
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)).symm
  | succ n ih =>
    have hq' : 0 < q := lt_trans zero_lt_one hq
    let d : ι → Fin q := fun i ↦ ⟨v i % q, Nat.mod_lt _ hq'⟩
    have b : ∀ i, v i / q < q ^ n := fun i ↦ (Nat.div_lt_iff_lt_mul hq').mpr
      (by rw [← pow_succ]; exact h i)
    obtain ⟨w,hw,ht,hc⟩ := ih (fun i ↦ v i / q) b
    refine ⟨w ++ [unit d], by simp [hw], (snoc w d).1.trans (congrArg (· + 1) ht), ?_⟩
    funext i
    rw [(snoc w d).2,hc]
    exact Nat.mod_add_div (v i) q

def origin (w : Word q ι) : ι → ℝ :=
  fun i ↦ q * (code w i : ℝ) / (q:ℝ)^ticks w

def letterMap (a : Letter q ι) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ (a.digit i).val + x i / (q:ℝ)^(a.jump+1)

/-- Identification with the actual composition, first letter on the left. -/
theorem evaluate (hq : 1 < q) (w : Word q ι) (x : ι → ℝ) (i : ι) :
    w.foldr letterMap x i = origin w i + x i / (q:ℝ)^ticks w := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hq
  induction w with
  | nil => simp [origin,ticks,code]
  | cons a w ih =>
    simp only [List.foldr_cons,letterMap,ih,origin,code,ticks,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,pow_add,pow_one]
    field_simp
    ring

end Cube

end RenewalWindow
end

/-! ### RenewalLattice -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Cube

variable {q : ℕ} {ι : Type*}

/-- The position and time in the criterion are the full translation
vector and the exponent of the inverse contraction. -/
def Hidden (q : ℕ) (V : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ v w : Word q ι, v.length = w.length ∧ ticks v = ticks w ∧
    origin v - origin w ≠ 0 ∧ origin v - origin w ∈ V

def integralPoint (z : ι → ℤ) : ι → ℝ := fun i ↦ z i

def lattice (V : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ z : ι → ℤ, z ≠ 0 ∧ integralPoint z ∈ V

lemma difference (v w : Word q ι) (h : ticks v = ticks w) :
    origin v - origin w = ((q:ℝ)/(q:ℝ)^ticks v) •
      integralPoint (fun i ↦ (code v i : ℤ) - code w i) := by
  funext i
  simp only [Pi.sub_apply,origin,Pi.smul_apply,smul_eq_mul,integralPoint,
    Int.cast_sub,Int.cast_natCast,h]
  ring

lemma scalar_ne (hq : 1 < q) (n : ℕ) :
    (q:ℝ)/(q:ℝ)^n ≠ 0 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hq
  positivity

lemma as_grid [Finite ι] (hq : 1 < q) (z : ι → ℤ) :
    ∃ v w : Word q ι, v.length = w.length ∧ ticks v = ticks w ∧
      origin v - origin w = ((q:ℝ)/(q:ℝ)^ticks v) • integralPoint z := by
  let plus := fun i ↦ (z i).toNat
  let minus := fun i ↦ (-z i).toNat
  obtain ⟨n,hn⟩ := Finite.bddAbove_range (fun i ↦ max (plus i) (minus i))
  have l (i : ι) : max (plus i) (minus i) < q ^ n := by
    have r : n < q ^ n :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (show 2 ≤ q from hq) n)
    exact lt_of_le_of_lt (hn ⟨i,rfl⟩) r
  obtain ⟨v,lv,tv,cv⟩ := grid hq n plus (fun i ↦ (max_lt_iff.mp (l i)).1)
  obtain ⟨w,lw,tw,cw⟩ := grid hq n minus (fun i ↦ (max_lt_iff.mp (l i)).2)
  refine ⟨v,w,lv.trans lw.symm,tv.trans tw.symm,?_⟩
  rw [difference v w (tv.trans tw.symm),cv,cw]
  have e : (fun i ↦ (plus i : ℤ) - minus i) = z :=
    funext fun i ↦ Int.toNat_sub_toNat_neg (z i)
  rw [e]

/-- For all dimensions and integer bases, a pair of words is hidden
exactly when the kernel contains a nonzero integer vector. -/
theorem hidden_iff [Finite ι] (hq : 1 < q) (V : Submodule ℝ (ι → ℝ)) :
    Hidden q V ↔ lattice V := by
  constructor
  · rintro ⟨v,w,_,h,hn,hm⟩
    rw [difference v w h] at hn hm
    refine ⟨fun i ↦ (code v i : ℤ) - code w i,?_,(V.smul_mem_iff (scalar_ne hq _)).mp hm⟩
    intro ez
    rw [ez] at hn
    apply hn
    simp [show integralPoint (0 : ι → ℤ) = 0 by funext; simp [integralPoint]]
  · rintro ⟨z,hz,hm⟩
    obtain ⟨v,w,len,t,d⟩ := as_grid hq z
    refine ⟨v,w,len,t,?_,?_⟩
    · rw [d]
      apply smul_ne_zero (scalar_ne hq _)
      intro e
      apply hz
      funext i
      have e' : ((z i):ℝ) = 0 := congrFun e i
      exact_mod_cast e'
    · rw [d,V.smul_mem_iff (scalar_ne hq _)]
      exact hm

end Cube

end RenewalWindow
end

/-! ### RenewalSlope -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Cube

def slope (t : ℝ) : (Bool → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj false + t • LinearMap.proj true

lemma slope_eq (t : ℝ) (x : Bool → ℝ) : slope t x = x false + t * x true := rfl

theorem rational {q : ℕ} (hq : 1 < q) (t : ℝ) :
    Hidden q (slope t).ker ↔ ∃ r : ℚ, (r:ℝ) = t := by
  rw [hidden_iff hq]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [LinearMap.mem_ker,slope_eq] at h
    change (z false:ℝ) + t * (z true:ℝ) = 0 at h
    have hne : (z true : ℝ) ≠ 0 := by
      intro ht
      rw [ht,mul_zero,add_zero] at h
      apply hz
      funext i
      cases i
      · exact_mod_cast h
      · exact_mod_cast ht
    refine ⟨-(z false:ℚ) / (z true:ℚ),?_⟩
    push_cast
    apply (div_eq_iff hne).mpr
    linarith
  · rintro ⟨r,rfl⟩
    let z : Bool → ℤ := fun i ↦ if i then (r.den:ℤ) else -r.num
    have n : z true ≠ 0 := by simp [z,r.den_ne_zero]
    refine ⟨z,fun e ↦ n (congrFun e true),?_⟩
    rw [LinearMap.mem_ker,slope_eq]
    have h : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    change ((-r.num:ℤ):ℝ) + (r:ℝ) * ((r.den:ℤ):ℝ) = 0
    rw [Int.cast_neg,Int.cast_natCast]
    rw [Rat.cast_def,div_mul_cancel₀ _ h,neg_add_cancel]

end Cube

end RenewalWindow
end
