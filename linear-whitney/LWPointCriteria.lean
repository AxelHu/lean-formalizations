import LWRepresentatives
import LWTaylorTest

/-!
Summation on a vector space of jets and the two numerical characterizations of
linear right inverses.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section JetStep

open scoped ContDiff

/-- Bounds on a single jet or on the entire real line, respectively. -/
def JetBound (P a : ℕ → ℝ) (L F : ℝ) : Prop :=
  ∀ n, |a n| ≤ F*L^n*P n

def LineBound (w : Weight) (g : ℝ → ℝ) (h G : ℝ) : Prop :=
  ∀ j x, |iteratedDeriv j g x| ≤ G*h^j*w.M j

def Realizes (a : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ j, iteratedDeriv j g 0 = a j

lemma smooth_derivative {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g x) x := by
  rw [iteratedDeriv_succ]
  have hj : (j : WithTop ℕ∞) < ∞ := by
    exact_mod_cast (WithTop.coe_lt_top j : (j : ℕ∞) < ⊤)
  exact (h.differentiable_iteratedDeriv j hj x).hasDerivAt

namespace Columns

/-- Every term of the operator is evaluated without a choice of scale. -/
def extend (f : Columns) (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n * f.f n x

def row (f : Columns) (a : ℕ → ℝ) (j : ℕ) (x : ℝ) :=
  ∑' n, a n * iteratedDeriv j (f.f n) x

variable {P a : ℕ → ℝ} {w : Weight} {f : Columns} {L F b C h : ℝ}

structure Fit (f : Columns) (P a : ℕ → ℝ) (w : Weight) (L F b C h : ℝ) : Prop where
  jet : JetBound P a L F
  bound : f.estimate P w b C h
  posL : 0 < L
  posF : 0 < F
  posb : 0 < b
  posC : 0 < C
  posh : 0 < h
  half : L*b = 1/2

def envelope (w : Weight) (F C h : ℝ) (j n : ℕ) := F*C*h^j*w.M j*(1/2:ℝ)^n

lemma summable_envelope (w : Weight) (F C h : ℝ) (j : ℕ) :
    Summable (envelope w F C h j) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left _

lemma Fit.term (hs : Fit f P a w L F b C h) (j n : ℕ) (x : ℝ) :
    ‖a n * iteratedDeriv j (f.f n) x‖ ≤ envelope w F C h j n := by
  rw [Real.norm_eq_abs,abs_mul]
  have hL := hs.posL
  have hF := hs.posF
  calc
    _ ≤ F*L^n*P n * |iteratedDeriv j (f.f n) x| :=
      mul_le_mul_of_nonneg_right (hs.jet n) (abs_nonneg _)
    _ ≤ F*L^n*(C*b^n*h^j*w.M j) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs.bound n j x) (by positivity)
    _ = _ := by rw [envelope,← hs.half,mul_pow]; ring

lemma Fit.sum (hs : Fit f P a w L F b C h) (j : ℕ) (x : ℝ) :
    Summable (fun n => a n * iteratedDeriv j (f.f n) x) :=
  Summable.of_norm_bounded (summable_envelope w F C h j) fun n => hs.term j n x

theorem Fit.estimate_row (hs : Fit f P a w L F b C h) (j : ℕ) (x : ℝ) :
    |f.row a j x| ≤ 2*F*C*h^j*w.M j := by
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (hs.sum j x).norm).trans
  apply ((hs.sum j x).norm.tsum_le_tsum (fun n => hs.term j n x)
    (summable_envelope w F C h j)).trans_eq
  unfold envelope
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

end Columns

end JetStep

section Synthesis

open scoped ContDiff
namespace Columns

variable {P a c : ℕ → ℝ} {w : Weight} {f : Columns} {L F b C h : ℝ}

/-- The entire sequence of ordinary derivatives, not a formal power series. -/
theorem Fit.synthesis (hs : Fit f P a w L F b C h) :
    Realizes a (f.extend a) ∧ LineBound w (f.extend a) h (2*F*C) := by
  have hg (j : ℕ) (x : ℝ) : HasDerivAt (f.row a j) (f.row a (j+1) x) x := by
    exact hasDerivAt_tsum (g := fun n t => a n * iteratedDeriv j (f.f n) t)
      (g' := fun n t => a n * iteratedDeriv (j+1) (f.f n) t)
      (summable_envelope w F C h (j+1))
      (fun n t => (smooth_derivative (f.cardinal n).smooth j t).const_mul (a n))
      (hs.term (j+1)) (hs.sum j 0) x
  obtain ⟨hsm,he⟩ := rows_smooth hg
  rw [show f.extend a = f.row a 0 by funext x; simp [extend,row]]
  refine ⟨⟨hsm,?_⟩,?_⟩
  · intro j
    rw [he,row]
    have ht (n : ℕ) :
        a n * iteratedDeriv j (f.f n) 0 = if n=j then a n else 0 := by
      rw [(f.cardinal n).origin]
      by_cases hnj : n = j
      · simp [hnj]
      simp [hnj,Ne.symm hnj]
    simp_rw [ht]
    exact tsum_ite_eq j a
  · intro j x
    rw [he]
    exact hs.estimate_row j x

def converges (f : Columns) (a : ℕ → ℝ) := ∀ x, Summable (fun n => a n * f.f n x)

lemma Fit.converges (hs : Fit f P a w L F b C h) : f.converges a := by
  intro x
  simpa using hs.sum 0 x

lemma add (ha : f.converges a) (hc : f.converges c) :
    f.extend (a+c) = f.extend a + f.extend c := by
  funext x
  simp only [extend,Pi.add_apply,add_mul,(ha x).tsum_add (hc x)]

lemma smul (f : Columns) (a : ℕ → ℝ) (t : ℝ) :
    f.extend (t • a) = t • f.extend a := by
  funext x
  simp only [extend,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

/-- Canonical linear domain of the pointwise series. -/
def domain (f : Columns) : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | f.converges a}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a c ha hc x
    simp only [Pi.add_apply,add_mul]
    exact (ha x).add (hc x)
  smul_mem' := by
    intro t a ha x
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact (ha x).mul_left t

def operator (f : Columns) : f.domain →ₗ[ℝ] (ℝ → ℝ) where
  toFun a := f.extend a
  map_add' a c := add a.property c.property
  map_smul' t a := f.smul a t

theorem Fit.member (hs : Fit f P a w L F b C h) :
    ∃ ha : a ∈ f.domain,
      Realizes a (f.operator ⟨a,ha⟩) ∧ LineBound w (f.operator ⟨a,ha⟩) h (2*F*C) :=
  ⟨hs.converges,hs.synthesis⟩
end Columns

end Synthesis

section Operator

/-- A precise operator estimate on the whole L-step. The linear domain
may be larger than the jet space of interest. -/
def Step (P : ℕ → ℝ) (w : Weight) {S : Submodule ℝ (ℕ → ℝ)}
    (E : S →ₗ[ℝ] (ℝ → ℝ)) (L C h : ℝ) : Prop :=
  ∀ (a : ℕ → ℝ) (F : ℝ), 0 < F → JetBound P a L F →
    ∃ ha : a ∈ S, Realizes a (E ⟨a,ha⟩) ∧ LineBound w (E ⟨a,ha⟩) h (C*F)

/-- A linear operator with step estimates in the Roumieu order. -/
def RightR (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∃ (S : Submodule ℝ (ℕ → ℝ)) (E : S →ₗ[ℝ] (ℝ → ℝ)),
    ∀ L : ℝ, 0 < L → ∃ h C : ℝ, 1 ≤ h ∧ 1 ≤ C ∧ Step P w E L C h

/-- A linear operator with step estimates in the Beurling order.
The estimates hold even on individual source steps. -/
def RightB (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∃ (S : Submodule ℝ (ℕ → ℝ)) (E : S →ₗ[ℝ] (ℝ → ℝ)),
    ∀ h : ℝ, 0 < h → ∃ L C : ℝ, 0 < L ∧ 1 ≤ C ∧ Step P w E L C h

variable {P : ℕ → ℝ} {w : Weight}

theorem R.operator (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) (hr : R P w) :
    RightR P w := by
  obtain ⟨f,hf⟩ := hr.columns hp h0
  refine ⟨f.domain,f.operator,?_⟩
  intro L hL
  obtain ⟨h,C,hh,hC,hc⟩ := hf (2*L) (by positivity)
  refine ⟨h,2*C,hh,by linarith,?_⟩
  intro a F hF ha
  have hs : f.Fit P a w L F (1/(2*L)) C h :=
    ⟨ha,hc,hL,hF,by positivity,zero_lt_one.trans_le hC,zero_lt_one.trans_le hh,
      by field_simp⟩
  rw [show 2*C*F = 2*F*C by ring]
  exact hs.member

theorem B.operator (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) (hb : B P w) :
    RightB P w := by
  obtain ⟨f,hf⟩ := hb.columns hp h0
  refine ⟨f.domain,f.operator,?_⟩
  intro h hh
  obtain ⟨b,hb',hc⟩ := hf h hh
  have hbp := zero_lt_one.trans_le hb'
  refine ⟨1/(2*b),2,by positivity,by norm_num,?_⟩
  intro a F hF ha
  have hs : f.Fit P a w (1/(2*b)) F b 1 h :=
    ⟨ha,hc,by positivity,hF,hbp,zero_lt_one,hh,by field_simp⟩
  simpa only [mul_one] using hs.member

end Operator

section Axes

variable {P : ℕ → ℝ} {w : Weight} {S : Submodule ℝ (ℕ → ℝ)}
  {E : S →ₗ[ℝ] (ℝ → ℝ)} {L C h : ℝ}

def axis (P : ℕ → ℝ) (n i : ℕ) := if i = n then P n else 0

lemma axis_bound (hp : ∀ i, 0 < P i) (hL : 0 < L) (n : ℕ) :
    JetBound P (axis P n) L (1/L^n) := by
  intro i
  unfold axis
  split
  · subst i
    rw [abs_of_pos (hp n),one_div,inv_mul_cancel₀ (by positivity),one_mul]
  · have hpi := hp i
    rw [abs_zero]
    positivity

/-- One step supplies actual columns. All steps then read estimates off
those same columns, including scales chosen only afterwards. -/
theorem Step.axes (hp : ∀ i, 0 < P i) (hL : 0 < L) (hs : Step P w E L C h) :
    ∃ q : Rays P, ∀ {b D H : ℝ}, 0 < b → Step P w E b D H →
      ∀ n : ℕ, Bounds w (q.F n) 1 (D/b^n) H := by
  have hax (n : ℕ) := hs _ _ (by positivity : 0 < 1/L^n) (axis_bound hp hL n)
  choose ha he hb using hax
  let F := fun n j => iteratedDeriv j (E ⟨axis P n,ha n⟩)
  have ht (n : ℕ) (_ : 0 < n) : Tower (F n) 1 :=
    fun j x _ => smooth_derivative (he n).1 j x
  have hm (n : ℕ) (_ : 0 < n) : Majorizes (F n) n (P n) :=
    fun j => ((he n).2 j).symm.le
  refine ⟨⟨fun i _ => hp i,F,ht,hm⟩,?_⟩
  intro b D H hbp hstep n i t _
  obtain ⟨_,_,h'⟩ := hstep _ _ (by positivity : 0 < 1/b^n) (axis_bound hp hbp n)
  rw [show D/b^n = D*(1/b^n) by ring]
  exact h' i t

theorem RightR.rays (hp : ∀ i, 0 < P i) (hs : RightR P w) :
    ∃ q : Rays P, q.roumieu w := by
  obtain ⟨S,E,hs⟩ := hs
  obtain ⟨_,_,_,_,h0⟩ := hs 1 zero_lt_one
  obtain ⟨q,hq⟩ := h0.axes hp zero_lt_one
  refine ⟨q,?_⟩
  intro b hb
  obtain ⟨H,D,hH,hD,hu⟩ := hs b hb
  exact ⟨H,D,hH,hD,fun n _ => hq hb hu n⟩

theorem RightB.rays (hp : ∀ i, 0 < P i) (hs : RightB P w) :
    ∃ q : Rays P, q.beurling w := by
  obtain ⟨S,E,hs⟩ := hs
  obtain ⟨_,_,hL,_,h0⟩ := hs 1 zero_lt_one
  obtain ⟨q,hq⟩ := h0.axes hp hL
  refine ⟨q,?_⟩
  intro H hH
  obtain ⟨b,D,hb,hD,hu⟩ := hs H hH
  refine ⟨max 1 (D/b),le_max_left _ _,?_⟩
  intro n hn j t ht
  apply (hq hb hu n j t ht).trans
  have hp' := w.M_pos j
  have hdp := zero_lt_one.trans_le hD
  have h : D/b^n ≤ max 1 (D/b)^n := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right 1 (D/b)) n)
    rw [div_pow]
    exact div_le_div_of_nonneg_right (le_self_pow₀ hD hn.ne') (by positivity)
  gcongr

end Axes

section TwoCriteria

variable {P : ℕ → ℝ} {w : Weight}

/-- The Roumieu test characterizes a single global linear right inverse
with the step estimates. Even simultaneous majorization on positive rays
on the unit interval forces the test. -/
theorem roumieu_criterion (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) :
    (R P w ↔ RightR P w) ∧ ((∃ q : Rays P, q.roumieu w) ↔ R P w) := by
  have hn : (∃ q : Rays P, q.roumieu w) → R P w := by
    rintro ⟨q,hq⟩
    exact q.necessary_R hq
  exact ⟨⟨R.operator hp h0,fun h => hn (h.rays hp)⟩,
    ⟨hn,fun h => (h.operator hp h0).rays hp⟩⟩

/-- The Beurling test. In this direction too, the necessity uses only
pointwise inequalities for columns, and the output in the converse is a
genuine linear map taking values in smooth functions on the whole line. -/
theorem beurling_criterion (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) :
    (B P w ↔ RightB P w) ∧ ((∃ q : Rays P, q.beurling w) ↔ B P w) := by
  have hn : (∃ q : Rays P, q.beurling w) → B P w := by
    rintro ⟨q,hq⟩
    exact q.necessary_B hq
  exact ⟨⟨B.operator hp h0,fun h => hn (h.rays hp)⟩,
    ⟨hn,fun h => (h.operator hp h0).rays hp⟩⟩

end TwoCriteria

end MixedWhitney.Linear
