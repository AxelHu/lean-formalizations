import PositiveWords
import Mathlib.Algebra.BigOperators.Fin
import RelativeGains
import MinimalOrbit
import PersistentDirections
import Mathlib.Analysis.SpecialFunctions.Exp
import PassageFoundations

/-! ### WordLaw -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

namespace Law
variable {I S : Type*} [Fintype I] (p : Law I)

def blocks (k : ℕ) : Law (Fin k → I) where
  p u := ∏ j, p.p (u j)
  pos u := prod_pos fun j _ => p.pos _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) i => p.p i)]
    simp [p.total]

/-- Expectation of an arbitrary cost on chronological words of fixed length. -/
def avg (n : ℕ) (F : List I → ℝ) :=
  ∑ u : Fin n → I, (p.blocks n).p u * F (List.ofFn u)

theorem avg_zero (F : List I → ℝ) : p.avg 0 F = F [] := by
  simp [avg,blocks]

theorem avg_cons (n : ℕ) (F : List I → ℝ) :
    p.avg (n+1) F = ∑ i, p.p i * p.avg n (fun u => F (i::u)) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  change (∏ j, p.p (Fin.cons (α := fun _ : Fin (n+1) => I) i u j)) *
    F (List.ofFn (Fin.cons (α := fun _ : Fin (n+1) => I) i u)) = _
  rw [Fin.prod_univ_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, blocks, mul_assoc]

theorem avg_run (f : I → S → S) (F : S → ℝ) (n : ℕ) (s : S) :
    p.avg n (fun w => F (follow f w s)) = (p.run f).atTime F n s := by
  induction n generalizing s with
  | zero => rw [avg_zero]; rfl
  | succ n ih =>
    rw [avg_cons, take_out]
    exact sum_congr rfl fun i _ => congrArg (p.p i * ·) (ih (f i s))

theorem avg_append (m n : ℕ) (F : List I → ℝ) :
    p.avg (m+n) F = p.avg m (fun u => p.avg n (fun v => F (u++v))) := by
  induction m generalizing F with
  | zero => simp [avg_zero]
  | succ m ih =>
    rw [Nat.succ_add,avg_cons,avg_cons]
    exact sum_congr rfl fun i _ => congrArg (p.p i * ·) (ih fun w => F (i::w))

theorem avg_mono {n : ℕ} {F G : List I → ℝ}
    (cmp : ∀ w, w.length = n → F w ≤ G w) : p.avg n F ≤ p.avg n G :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (cmp _ List.length_ofFn) ((p.blocks n).pos u).le

theorem avg_const (n : ℕ) (C : ℝ) : p.avg n (fun _ => C) = C := by
  rw [avg, ← sum_mul,(p.blocks n).total,one_mul]

theorem avg_smul (n : ℕ) (C : ℝ) (F : List I → ℝ) :
    p.avg n (fun w => C * F w) = C * p.avg n F := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_add (n : ℕ) (F G : List I → ℝ) :
    p.avg n (fun w => F w + G w) = p.avg n F + p.avg n G := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sum {J : Type*} (s : Finset J) (n : ℕ) (F : J → List I → ℝ) :
    p.avg n (fun w => ∑ j ∈ s, F j w) = ∑ j ∈ s, p.avg n (F j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

end Law

end Passage
end FlagRecovery.Barrier
end

/-! ### DriftPotential -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

/-- The potential is allowed to depend on the accuracy. Its deviation
    from log norm is bounded independently of that choice. -/
def NearDrift (p : Law I) (T : I → V →L[ℝ] V) (W : Submodule ℝ V) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ H : V → ℝ, ∀ x, piece T W x →
    |H x - height x| ≤ D ∧ (vectors p T).step H x ≤ H x + ε

theorem LeastOrbit.drift [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (simple : SimpleAction T)
    (slow : NoGrowth p T) :
    ∃ D ≥ 0, NearDrift p T W D := by
  obtain ⟨D,hD,osc⟩ := h.oscillation inj p simple
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.nz
  have oy : piece T W y := ⟨ny,W,trip_self T W,hy⟩
  refine ⟨D,hD,fun ε he => ?_⟩
  obtain ⟨L,hL,bound⟩ := slow ε he
  have pos : 0 < (L:ℝ) := by positivity
  let P := vectors p T
  let c := ∑ j ∈ range L, gain p T j y
  let H (x : V) := (L:ℝ)⁻¹ * (P.pot height L x - c)
  refine ⟨H,fun x ox => ⟨?_,?_⟩⟩
  · have bd : |∑ j ∈ range L, (gain p T j x - gain p T j y)| ≤ L*D := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (g := fun _ => D) fun j _ => ?_).trans_eq (by simp)
      exact abs_sub_le_iff.mpr ⟨osc j x y ox oy,osc j y x oy ox⟩
    have e : H x - height x = (L:ℝ)⁻¹ *
        ∑ j ∈ range L, (gain p T j x - gain p T j y) := by
      rw [sum_sub_distrib]
      have id : ∑ j ∈ range L, gain p T j x = P.pot height L x - L * height x := by
        simp [gain,P,Chain.pot,sum_sub_distrib]
      rw [id]
      change (L:ℝ)⁻¹ * (P.pot height L x - c) - height x =
        (L:ℝ)⁻¹ * (P.pot height L x - L*height x - c)
      field_simp
      ring
    rw [e,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    exact bd
  · have lo : P.atTime height L x - height x ≤ (L:ℝ) * ε :=
      (sub_le_iff_le_add'.mpr (log_dominates (p := p) inj _ ox.1)).trans bound.le
    change P.step H x ≤ _
    unfold H
    rw [Chain.step_smul,Chain.step_sub,Chain.step_const]
    have k := P.pot_diff height L x
    rw [inv_mul_le_iff₀ pos, mul_add, mul_inv_cancel_left₀ pos.ne']
    linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### LetterBias -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

namespace Law

variable {I S : Type*} [Fintype I] (p : Law I)

def avg1 (F : I → ℝ) := ∑ i, p.p i * F i

theorem avg1_const (a : ℝ) : p.avg1 (fun _ => a) = a := by
  rw [avg1,← sum_mul,p.total,one_mul]

theorem avg1_mono {F G : I → ℝ} (h : ∀ i, F i ≤ G i) :
    p.avg1 F ≤ p.avg1 G :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (p.pos i).le

theorem avg1_scale (c : ℝ) (F : I → ℝ) :
    p.avg1 (fun i => c*F i) = c*p.avg1 F := by
  rw [avg1,avg1,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

open scoped Classical in
/-- With probability t replace the ordinary draw by the letter w. -/
def insert (w : I) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : Law I where
  p j := (1-t) * p.p j + if j = w then t else 0
  pos j := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (p.pos j))
    (by split; exact ht.1.le; exact le_rfl)
  total := by rw [sum_add_distrib,← mul_sum,p.total];simp

theorem insert_avg (w : I) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (F : I → ℝ) :
    (p.insert w ht).avg1 F = (1-t)*p.avg1 F + t*F w := by
  classical
  simp only [avg1,insert,add_mul,ite_mul,zero_mul,sum_add_distrib,mul_assoc]
  rw [← mul_sum]
  simp

def expense (q : Law I) := q.avg1 fun j => q.p j / p.p j

theorem expense_nonneg (q : Law I) : 0 ≤ p.expense q := by
  exact sum_nonneg fun i _ => mul_nonneg (q.pos _).le (div_nonneg (q.pos _).le (p.pos _).le)

theorem expense_insert (w : I) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    p.expense (p.insert w ht) ≤ 1 + t^2 / p.p w := by
  let q := p.insert w ht
  have norm : p.avg1 (fun j => q.p j / p.p j) = 1 := by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) q.total
    exact mul_div_cancel₀ _ (p.pos j).ne'
  have atw : q.p w = (1-t)*p.p w+t := by simp [q,insert]
  rw [expense,insert_avg,norm,atw]
  have h := p.pos w
  field_simp
  nlinarith [mul_nonneg h.le (sq_nonneg t)]

end Law

end Passage
end FlagRecovery.Barrier
end

/-! ### BlockSteps -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def grouped (T : I → V →L[ℝ] V) (k : ℕ) (i : Fin k → I) :=
  prodOp T (List.ofFn i)

omit [Fintype I] in
theorem grouped_inj (h : ∀ i, Function.Injective (T i)) (k : ℕ) (i : Fin k → I) :
    Function.Injective (grouped T k i) := prod_inj h _

omit [Fintype I] in
theorem grouped_get (T : I → V →L[ℝ] V) (w : List I) :
    grouped T w.length w.get = prodOp T w := by
  rw [grouped,List.ofFn_get]

theorem vector_group (p : Law I) (T : I → V →L[ℝ] V) (H : V → ℝ)
    (k : ℕ) (x : V) :
    (vectors (p.blocks k) (grouped T k)).step H x = (vectors p T).atTime H k x := by
  have h := p.avg_run (fun i y => T i y) H k x
  simp only [app] at h
  exact h

theorem operator_group (p : Law I) (T : I → V →L[ℝ] V)
    (H : (V →L[ℝ] V) → ℝ) (k n : ℕ) (B : V →L[ℝ] V) :
    (opChain (p.blocks k) (grouped T k)).atTime H n B =
    (opChain p T).atTime H (k*n) B := by
  induction n generalizing B with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Chain.time_succ, funext ih,Nat.mul_succ,Nat.add_comm,← time_then]
    have h := p.avg_run (fun i A => T i*A) ((opChain p T).atTime H (k*n)) k B
    simp only [app_matrix] at h
    exact h

theorem vector_time (p : Law I) (T : I → V →L[ℝ] V) (F : V → ℝ)
    (k : ℕ) (x : V) :
    p.avg k (fun w => F (prodOp T w x)) = (vectors p T).atTime F k x := by
  simpa only [app] using p.avg_run (fun i y => T i y) F k x

theorem operator_time (p : Law I) (T : I → V →L[ℝ] V)
    (F : (V →L[ℝ] V) → ℝ) (k : ℕ) :
    p.avg k (fun w => F (prodOp T w)) = (opChain p T).atTime F k 1 := by
  simpa only [app_matrix,mul_one] using p.avg_run (fun i B => T i * B) F k 1

end Passage
end FlagRecovery.Barrier
end

/-! ### BiasPrice -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

namespace Law

variable {I S : Type*} [Fintype I] (p q : Law I)

theorem compare_avg (F : I → ℝ) :
    (q.avg1 F)^2 ≤ p.expense q * p.avg1 (fun i => F i ^ 2) := by
  let a (i : I) := q.p i / Real.sqrt (p.p i)
  let b (i : I) := Real.sqrt (p.p i) * F i
  have pair (i : I) : a i * b i = q.p i * F i := by
    unfold a b
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (p.pos _)).ne']
  have aa (i : I) : a i ^ 2 = q.p i * (q.p i / p.p i) := by
    unfold a
    rw [div_pow,Real.sq_sqrt (p.pos i).le]
    ring
  have bb (i : I) : b i ^ 2 = p.p i * F i ^ 2 := by
    unfold b
    rw [mul_pow,Real.sq_sqrt (p.pos i).le]
  simpa only [pair,aa,bb] using sum_mul_sq_le_sq_mul_sq univ a b

/-- Conditional Cauchy--Schwarz. Each independent change of law
    spends precisely one factor of the second density moment. -/
theorem compare_run (f : I → S → S) (F : S → ℝ) (n : ℕ) (s : S) :
    ((q.run f).atTime F n s)^2 ≤
      (p.expense q)^n * (p.run f).atTime (fun z => F z ^ 2) n s := by
  induction n generalizing s with
  | zero => simp [Chain.time_zero]
  | succ n ih =>
    let g (i : I) := (q.run f).atTime F n (f i s)
    let h (i : I) := (p.run f).atTime (fun z => F z ^ 2) n (f i s)
    have k : p.avg1 (fun i => g i ^ 2) ≤ p.expense q ^ n * p.avg1 h := by
      rw [← p.avg1_scale]
      exact p.avg1_mono fun i => ih (f i s)
    refine (p.compare_avg q g).trans ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left k (p.expense_nonneg q)

theorem price_bound {t B : ℝ} (w : I) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (n : ℕ) (bill : (n:ℝ) * t^2 ≤ B) :
    p.expense (p.insert w ht) ^ n ≤ Real.exp (B / p.p w) := by
  have low := p.expense_nonneg (p.insert w ht)
  have hi := (p.expense_insert w ht).trans
    ((add_comm _ _).le.trans (Real.add_one_le_exp _))
  refine (pow_le_pow_left₀ low hi n).trans ?_
  rw [← Real.exp_nat_mul,← mul_div_assoc]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right bill (p.pos _).le)

end Law

end Passage
end FlagRecovery.Barrier
end

/-! ### PositivePowers -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

/-- Convexity bounds for a supermartingale increment z.
    Truncating only the starting value gives the right tangent terms. -/
theorem plus_square {x z J : ℝ} (h : |z| ≤ J) :
    max (x+z) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * z + J^2 := by
  have hz : z^2 ≤ J^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 : max (x+z) 0 ≤ |max x 0+z| :=
    max_le ((add_le_add_left (le_max_left _ _) z).trans (le_abs_self _)) (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [sq_abs] at h2
  linarith

theorem plus_fourth {x z J : ℝ} (h : |z| ≤ J) :
    max (x+z) 0 ^ 4 ≤ max x 0 ^ 4 + 4 * max x 0 ^ 3 * z +
      8*J^2 * max x 0 ^ 2 + 3*J^4 := by
  let a := max x 0
  have hz : z^2 ≤ J^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 : z^4 ≤ J^4 := by
    rw [show z^4=(z^2)^2 by ring,show J^4=(J^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hz 2
  have h1 : max (x+z) 0 ≤ |a+z| :=
    max_le ((add_le_add_left (le_max_left _ _) z).trans (le_abs_self _)) (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 4
  rw [show |a+z|^4 = (a+z)^4 by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs]] at h2
  change _ ≤ a^4 + 4*a^3*z + 8*J^2*a^2 + 3*J^4
  linarith [sq_nonneg (a*z-z^2),mul_le_mul_of_nonneg_left hz (sq_nonneg a)]

theorem add_four {x y : ℝ} : (x+y)^4 ≤ 8*x^4+8*y^4 := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith [sq_nonneg (x-y)]
  linarith [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

/-- The coefficient on x^4 must be smaller than two to sum the two child
    maxima at each dyadic scale. -/
theorem front_four {x y : ℝ} : (x+y)^4 ≤ (3/2:ℝ)*x^4+2000*y^4 := by
  have h : (x+y)^2 ≤ 11/10*x^2+11*y^2 := by linarith [sq_nonneg (x-10*y)]
  have q := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith [sq_nonneg (x^2-50*y^2),sq_nonneg (x^2),sq_nonneg (y^2)]

end Passage
end FlagRecovery.Barrier
end

/-! ### DescentMoments -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {S I : Type*} [Fintype I] {P : Chain S I} {A : S → Prop}
    {H : S → ℝ} {r J : ℝ}

/-- A deterministic downward slope, with bounded jumps after centering. -/
structure Descent (P : Chain S I) (A : S → Prop) (H : S → ℝ) (r J : ℝ) : Prop where
  ok : ∀ x, A x → ∀ i, A (P.move x i)
  drift : ∀ x, A x → P.step H x + r ≤ H x
  jump : ∀ x, A x → ∀ i, |H (P.move x i) - H x + r| ≤ J

def upperAt (H : S → ℝ) (u r : ℝ) (k n : ℕ) (s : S) :=
  max (H s - u + n*r) 0 ^ k

namespace Descent

variable (d : Descent P A H r J)

include d

theorem tangent {x : S} (hx : A x) {f : S → ℝ} {C k : ℝ} (hk : 0 ≤ k)
    (bound : ∀ i, f (P.move x i) ≤ C + k*(H (P.move x i)-H x+r)) :
    P.step f x ≤ C := by
  have cmp := P.step_mono (s := x) (f := f)
    (g := fun y => C+k*(H y-H x+r)) bound
  simp only [Chain.step_add,Chain.step_const,Chain.step_smul,Chain.step_sub] at cmp
  have lo : P.step H x - H x + r ≤ 0 := by linarith [d.drift x hx]
  linarith [mul_nonpos_of_nonneg_of_nonpos hk lo]

theorem second (n : ℕ) (u : ℝ) (x : S) (hx : A x) :
    P.step (upperAt H u r 2 (n+1)) x ≤ upperAt H u r 2 n x + J^2 := by
  let a := H x-u+(n:ℝ)*r
  refine d.tangent hx (k := 2*max a 0) (by positivity) (fun i => ?_)
  have e : H (P.move x i)-u+((n+1:ℕ):ℝ)*r =
      a + (H (P.move x i)-H x+r) := by unfold a;push_cast;ring
  unfold upperAt
  rw [e]
  have h := plus_square (x := a) (d.jump x hx i)
  unfold a at *
  linarith

theorem fourth (n : ℕ) (u : ℝ) (x : S) (hx : A x) :
    P.step (upperAt H u r 4 (n+1)) x ≤
      upperAt H u r 4 n x + 8*J^2 * upperAt H u r 2 n x + 3*J^4 := by
  let a := H x-u+(n:ℝ)*r
  refine d.tangent hx (k := 4*max a 0 ^ 3) (by positivity) (fun i => ?_)
  have e : H (P.move x i)-u+((n+1:ℕ):ℝ)*r =
      a + (H (P.move x i)-H x+r) := by unfold a;push_cast;ring
  unfold upperAt
  rw [e]
  have h := plus_fourth (x := a) (d.jump x hx i)
  unfold a at *
  linarith

theorem moments (n : ℕ) {x : S} (hx : A x) :
    P.atTime (upperAt H (H x) r 2 n) n x ≤ n*J^2 ∧
    P.atTime (upperAt H (H x) r 4 n) n x ≤ 4*J^4 * (n:ℝ)^2 := by
  induction n with
  | zero => simp [Chain.time_zero,upperAt]
  | succ n ih =>
    have sq := time_on P d.ok (d.second n (H x)) n hx
    have fh := time_on P d.ok (d.fourth n (H x)) n hx
    have next (f : S → ℝ) : P.atTime (P.step f) n x = P.atTime f (n+1) x :=
      time_then P f n 1 x
    simp only [next,Chain.time_add,Chain.time_const,Chain.time_smul] at sq fh
    push_cast
    exact ⟨by linarith [ih.1],by
      linarith [ih.2,mul_le_mul_of_nonneg_left ih.1 (sq_nonneg J),sq_nonneg (J^2)]⟩

end Descent

end Passage
end FlagRecovery.Barrier
end

/-! ### TestingRays -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

open Filter Topology

/-- Finitely many rays in the chosen pieces test all operator norms. -/
theorem LeastOrbit.tests [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (simple : SimpleAction T) :
    ∃ (F : Finset V) (D : ℝ), 0 ≤ D ∧ (∀ v ∈ F, piece T W v) ∧
    ∀ B : V →L[ℝ] V, B ≠ 0 → ∃ v ∈ F, height B ≤ D + (height (B v) - height v) := by
  classical
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.nz
  have oz : piece T W z := ⟨nz,W,trip_self _ _,hz⟩
  let K := Metric.sphere (0 : V →L[ℝ] V) 1
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  have hc : IsCompact K := isCompact_sphere _ _
  let good (A : Set (V →L[ℝ] V)) := ∃ (F : Finset V) (c : ℝ), 0 < c ∧
    (∀ v ∈ F, piece T W v) ∧ ∀ B ∈ A, ∃ v ∈ F, c*‖v‖ ≤ ‖B v‖
  have big : good K := by
    refine hc.induction_on (p := good) ⟨∅,1,one_pos,by simp,by simp⟩ ?_ ?_ ?_
    · rintro s t sub ⟨F,c,pc,ok,b⟩
      exact ⟨F,c,pc,ok,fun B hB => b B (sub hB)⟩
    · rintro s t ⟨F,c,pc,ok,b⟩ ⟨G,r,pr,ok',b'⟩
      refine ⟨F ∪ G,min c r,lt_min pc pr,?_,?_⟩
      · intro v hv
        exact (mem_union.mp hv).elim (ok v) (ok' v)
      rintro B (hs|ht)
      · obtain ⟨v,hv,hv'⟩ := b _ hs
        exact ⟨v,mem_union_left _ hv,
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hv'⟩
      obtain ⟨v,hv,hv'⟩ := b' _ ht
      exact ⟨v,mem_union_right _ hv,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans hv'⟩
    · intro B hb
      have nn : B ≠ 0 := norm_pos_iff.mp (by
        rw [show ‖B‖ = 1 by simpa [K] using hb]; exact one_pos)
      obtain ⟨w,hw⟩ := align_word simple nz nn
      let v := prodOp T w z
      have nv := oz.stays inj w
      have av : 0 < ‖v‖ := norm_pos_iff.mpr nv.1
      have pB : 0 < ‖B v‖ := norm_pos_iff.mpr hw
      let c := ‖B v‖ / 2 / ‖v‖
      let A := {C : V →L[ℝ] V | c*‖v‖ < ‖C v‖}
      have near : A ∈ 𝓝 B :=
        ((ContinuousLinearMap.apply ℝ V v).continuous.norm.tendsto B).eventually
          (Ioi_mem_nhds (show c*‖v‖ < ‖B v‖ by
            unfold c;rw [div_mul_cancel₀ _ av.ne'];exact half_lt_self pB))
      refine ⟨A,mem_nhdsWithin_of_mem_nhds near,{v},c,by unfold c; positivity,?_,?_⟩
      · simpa using nv
      exact fun D hD => ⟨v,mem_singleton_self _,(show c*‖v‖ < ‖D v‖ from hD).le⟩
  obtain ⟨F,c,hc,ok,b⟩ := big
  refine ⟨F,|Real.log c|,abs_nonneg _,ok,fun B hn => ?_⟩
  have pb := norm_pos_iff.mpr hn
  obtain ⟨v,hv,k⟩ := b (‖B‖⁻¹ • B) (by simpa [K] using normalize hn)
  have pv := norm_pos_iff.mpr (ok v hv).1
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pb),
    le_inv_mul_iff₀ pb] at k
  have g := Real.log_le_log (mul_pos pb (mul_pos hc pv)) k
  rw [Real.log_mul pb.ne' (by positivity),Real.log_mul hc.ne' pv.ne'] at g
  refine ⟨v,hv,?_⟩
  unfold height
  linarith [neg_le_abs (Real.log c)]

end Passage
end FlagRecovery.Barrier
end

/-! ### CheapTilt -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def replaceLaw (p : Law I) (w : List I) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :=
  (p.blocks w.length).insert w.get ht

theorem biased_step (p : Law I) (T : I → V →L[ℝ] V) (w : List I)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (H : V → ℝ) (x : V) :
    (vectors (replaceLaw p w ht) (grouped T w.length)).step H x =
      (1-t)*(vectors p T).atTime H w.length x + t*H (prodOp T w x) := by
  rw [← vector_group,← grouped_get T w]
  exact Law.insert_avg (p.blocks w.length) w.get ht (fun i => H (grouped T w.length i x))

omit [Fintype I] in
theorem vector_upper {B : V →L[ℝ] V} {x : V} (inj : Function.Injective B) (hx : x ≠ 0) :
    height (B x) ≤ height B + height x := by
  have pos : B x ≠ 0 := fun e => hx (inj (e.trans (map_zero _).symm))
  have nz : B ≠ 0 := fun e => pos (by rw [e];rfl)
  have le := Real.log_le_log (norm_pos_iff.mpr pos) (B.le_opNorm x)
  rwa [Real.log_mul (norm_ne_zero_iff.mpr nz) (norm_ne_zero_iff.mpr hx)] at le

theorem step_repeat {S : Type*} (P : Chain S I) {A : S → Prop} {F : S → ℝ} {ε : ℝ}
    (ok : ∀ s, A s → ∀ i, A (P.move s i))
    (step : ∀ s, A s → P.step F s ≤ F s + ε) (n : ℕ) {s : S} (hs : A s) :
    P.atTime F n s ≤ F s + n*ε := by
  induction n generalizing s with
  | zero => simp [Chain.time_zero]
  | succ n ih =>
    have e := P.step_mono (s := s) (f := P.atTime F n)
      (g := fun y => F y + n*ε) (fun i => ih (ok _ hs i))
    rw [Chain.step_add,Chain.step_const] at e
    rw [Chain.time_succ,Nat.cast_succ]
    linarith [step _ hs]

/-- The cost of prescribing a whole block is paid at its endpoints.
    The potential can be chosen again at each replacement probability. -/
theorem NearDrift.bias [FiniteDimensional ℝ V] {D : ℝ}
    (d : NearDrift p T W D) (hd : 0 ≤ D) (inj : ∀ i, Function.Injective (T i))
    {w : List I} (len : 0 < w.length) {s : ℝ} (low : height (prodOp T w) + s ≤ -(2*D+1)) :
    ∃ K > 0, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1, ∃ H : V → ℝ,
      (∀ x, piece T W x → |H x - height x| ≤ D) ∧
      Descent (vectors (replaceLaw p w ht) (grouped T w.length)) (piece T W) H (t*s) K := by
  obtain ⟨J,pJ,jump⟩ := jump_height (grouped_inj inj w.length)
  refine ⟨J+2*D+|s|,by positivity,fun t ht => ?_⟩
  have pt := ht.1
  have ft := ht.2
  have pk : 0 < (w.length:ℝ) := by positivity
  obtain ⟨H,h⟩ := d _ (div_pos pt pk)
  refine ⟨H,fun x hx => (h x hx).1,fun x hx i => hx.stays inj (List.ofFn i),?_,?_⟩
  · intro x hx
    have normal := step_repeat (vectors p T) (A := piece T W) (F := H)
      (piece_step inj) (fun z hz => (h z hz).2) w.length hx
    rw [mul_div_cancel₀ _ pk.ne'] at normal
    have forced : H (prodOp T w x) ≤ H x - s - 1 := by
      linarith [(abs_le.mp (h x hx).1).1,(abs_le.mp (h _ (hx.stays inj w)).1).2,
        vector_upper (prod_inj inj w) hx.1]
    rw [biased_step]
    linarith [mul_le_mul_of_nonneg_left normal (sub_nonneg.mpr ft.le),
      mul_le_mul_of_nonneg_left forced pt.le,sq_nonneg t]
  intro x hx i
  let z := grouped T w.length i x
  have k : piece T W z := hx.stays inj (List.ofFn i)
  have j : |height z - height x| ≤ J := jump x hx.1 i
  have e : |t*s| ≤ |s| := by
    rw [abs_mul,abs_of_pos pt]
    exact mul_le_of_le_one_left (abs_nonneg _) ft.le
  change |H z-H x+t*s| ≤ _
  have b := abs_le.mp j
  have a := abs_le.mp (h z k).1
  have c := abs_le.mp (h x hx).1
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]

end Passage
end FlagRecovery.Barrier
end

/-! ### OperatorFourth -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def bill (T : I → V →L[ℝ] V) (r : ℝ) (w : List I) :=
  height (prodOp T w) + w.length * r

def cost4 (f : List I → ℝ) (w : List I) := max (f w) 0 ^ 4

/-- The dyadic lengths suffice, including for subsequent block extensions. -/
def Fourth (p : Law I) (f : List I → ℝ) (K : ℝ) :=
  ∀ j : ℕ, p.avg (2^j) (cost4 f) ≤ K * (((2^j:ℕ):ℝ))^2

/-- At a common threshold L, the constant K may depend on the fixed word
    and the requested slope, but is uniform in the insertion probability. -/
def Responsive (p : Law I) (T : I → V →L[ℝ] V) :=
  ∃ L ≥ 0, ∀ w : List I, 0 < w.length → ∀ s : ℝ, height (prodOp T w) + s ≤ -L →
    ∃ K ≥ 0, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1,
      Fourth (replaceLaw p w ht) (bill (grouped T w.length) (t*s)) K

theorem raise_test {x y b : ℝ} (hb : 0 ≤ b) (h : x ≤ b + y) :
    max x 0 ^ 4 ≤ 8 * b^4 + 8 * max y 0 ^ 4 := by
  have p : 0 ≤ max y 0 := le_max_right _ _
  have k : max x 0 ≤ b + max y 0 :=
    max_le (by linarith [le_max_left y 0]) (add_nonneg hb p)
  exact (pow_le_pow_left₀ (le_max_right _ _) k 4).trans add_four

theorem fourth_by_tests [Nontrivial V] (p : Law I) (inj : ∀ i, Function.Injective (T i))
    {A : V → Prop} {H : V → ℝ} {D B r J : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    (near : ∀ x, A x → |H x - height x| ≤ D)
    (d : Descent (vectors p T) A H r J) (F : Finset V) (ok : ∀ x ∈ F, A x)
    (tests : ∀ B' : V →L[ℝ] V, B' ≠ 0 → ∃ v ∈ F,
      height B' ≤ B + (height (B' v) - height v)) :
    Fourth p (bill T r) (8*(B+2*D)^4 + 8*(F.card*(4*J^4))) := by
  intro j
  let n := 2^j
  let u (x : V) (w : List I) := upperAt H (H x) r 4 n (prodOp T w x)
  have stable (x : V) (hx : A x) (w : List I) : A (prodOp T w x) := by
    induction w generalizing x with
    | nil => exact hx
    | cons i w ih => exact ih _ (d.ok x hx i)
  have bound (w : List I) (len : w.length = n) :
      cost4 (bill T r) w ≤ 8*(B+2*D)^4 + 8*∑ x ∈ F, u x w := by
    obtain ⟨x,hx,k⟩ := tests _ (inj_nonzero (prod_inj inj w))
    have h1 := (abs_le.mp (near x (ok _ hx))).2
    have h2 := (abs_le.mp (near _ (stable _ (ok x hx) w))).1
    have q : bill T r w ≤ B + 2*D + (H (prodOp T w x) - H x + n*r) := by
      rw [bill,len]
      linarith
    have u0 : u x w ≤ ∑ z ∈ F, u z w :=
      single_le_sum (f := fun z => u z w) (fun _ _ => by unfold u upperAt; positivity) hx
    exact (raise_test (by positivity) q).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left u0 (by norm_num)))
  have each (x : V) (hx : x ∈ F) : p.avg n (u x) ≤ 4*J^4*(n:ℝ)^2 := by
    unfold u
    rw [vector_time]
    exact (d.moments n (ok _ hx)).2
  have tot : (∑ x ∈ F, p.avg n (u x)) ≤ F.card * (4*J^4*(n:ℝ)^2) :=
    (sum_le_sum each).trans_eq (by simp)
  refine (p.avg_mono bound).trans ?_
  rw [Law.avg_add,Law.avg_const,Law.avg_smul,Law.avg_sum _ F n u]
  have m : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ 2^j by exact Nat.one_le_pow j 2 (by decide))
  change _ ≤ _ * (n:ℝ)^2
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ m (n := 2))
    (show 0 ≤ (B+2*D)^4 by positivity)]

end Passage
end FlagRecovery.Barrier
end

/-! ### SimpleResponse -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

/-- The operator moment estimate for one ordinary irreducible action.
    The same threshold is used for every word and every requested slope. -/
theorem simple_response [Nontrivial V] [FiniteDimensional ℝ V]
    (inj : ∀ i, Function.Injective (T i))
    (simple : SimpleAction T) (slow : NoGrowth p T) : Responsive p T := by
  obtain ⟨U,h⟩ := least_orbit inj
  obtain ⟨D,hd,drift⟩ := h.drift inj simple slow
  obtain ⟨F,B,hb,ok,tests⟩ := h.tests inj simple
  refine ⟨2*D+1,by positivity,fun w len s low => ?_⟩
  obtain ⟨J,hJ,step⟩ := drift.bias hd inj len low
  refine ⟨8*(B+2*D)^4 + 8*(F.card*(4*J^4)),by positivity,fun t ht => ?_⟩
  obtain ⟨H,near,d⟩ := step t ht
  exact fourth_by_tests _ (grouped_inj inj _) hd hb near d F ok tests

omit [Fintype I] in
theorem bill_empty [Nontrivial V] (T : I → V →L[ℝ] V) (r : ℝ) :
    bill T r [] = 0 := by simp [bill,height,prodOp]

omit [Fintype I] in
theorem bill_sub [Nontrivial V] (inj : ∀ i, Function.Injective (T i)) (r : ℝ)
    (u v : List I) : bill T r (u++v) ≤ bill T r u + bill T r v := by
  simp only [bill,prod_append,List.length_append,Nat.cast_add]
  linarith [comp_log (prod_inj inj v) (prod_inj inj u)]

end Passage
end FlagRecovery.Barrier
end
