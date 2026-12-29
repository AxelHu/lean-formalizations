import ReplacementDrift
import TriangularProducts
import OperatorGrowth

/-! ### FourthAlgebra -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ}

theorem Fourth.combine {K L : ℝ} {h : List I → ℝ}
    (u : Fourth p f K) (v : Fourth p g L)
    (bound : ∀ w, h w ≤ max (f w) 0 + max (g w) 0) :
    Fourth p h (8*K+8*L) := by
  intro j
  have le (w : List I) : cost4 h w ≤ 8*cost4 f w + 8*cost4 g w := by
    have z := add_nonneg (le_max_right (f w) 0) (le_max_right (g w) 0)
    exact (pow_le_pow_left₀ (le_max_right _ _) (max_le (bound w) z) 4).trans add_four
  have k := p.avg_mono (n := 2^j) (fun w _ => le w)
  rw [Law.avg_add,Law.avg_smul,Law.avg_smul] at k
  linarith [u j,v j]

theorem Fourth.scale {K : ℝ} {h : List I → ℝ}
    (u : Fourth p f K) (ha : 0 ≤ a) (bound : ∀ w, h w ≤ a*f w) :
    Fourth p h (a^4*K) := by
  intro j
  have le (w : List I) : cost4 h w ≤ a^4*cost4 f w := by
    rw [cost4,cost4,← mul_pow]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 4
    · exact (bound w).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    exact mul_nonneg ha (le_max_right _ _)
  refine (p.avg_mono (fun w _ => le w)).trans ?_
  rw [Law.avg_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u j) (by positivity)

end Passage
end FlagRecovery.Barrier
end

/-! ### JoinedBlocks -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- Chronological concatenation of equal-length blocks. -/
def joinBlocks (u : List (Fin k → I)) := (u.map List.ofFn).flatten

omit [Fintype I] in
theorem join_cons (i : Fin k → I) (u : List (Fin k → I)) :
    joinBlocks (i::u) = List.ofFn i ++ joinBlocks u := rfl

omit [Fintype I] in
theorem join_plus (u v : List (Fin k → I)) :
    joinBlocks (u++v) = joinBlocks u ++ joinBlocks v := by
  simp [joinBlocks]

omit [Fintype I] in
theorem join_length (u : List (Fin k → I)) :
    (joinBlocks u).length = u.length*k := by
  induction u with
  | nil => simp [joinBlocks]
  | cons i u ih =>
    simp only [join_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

omit [Fintype I] in
theorem join_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : I → V →L[ℝ] V) (u : List (Fin k → I)) :
    prodOp T (joinBlocks u) = prodOp (grouped T k) u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [join_cons,prod_append,ih]; rfl

theorem Law.avg_join (p : Law I) (f : List I → ℝ) (k n : ℕ) :
    (p.blocks k).avg n (fun u => f (joinBlocks u)) = p.avg (n*k) f := by
  induction n generalizing f with
  | zero => rw [Law.avg_zero,zero_mul,Law.avg_zero]; rfl
  | succ n ih =>
    rw [Law.avg_cons,Nat.succ_mul,Nat.add_comm,Law.avg_append]
    change _ = ∑ u : Fin k → I, (p.blocks k).p u * p.avg (n*k) (fun v => f (List.ofFn u ++ v))
    refine sum_congr rfl (fun u _ => congrArg (_ * ·) ?_)
    exact ih (fun x => f (List.ofFn u ++ x))

theorem Fourth.below {K : ℝ} (h : Fourth p g K) (hg : ∀ u, f u ≤ g u) :
    Fourth p f K := by
  intro j
  refine (p.avg_mono (fun u _ => ?_)).trans (h j)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hg u) le_rfl) 4

end Passage
end FlagRecovery.Barrier
end

/-! ### WordControl -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

def shifted (f : List I → ℝ) (r : ℝ) (u : List (Fin k → I)) :=
  f (joinBlocks u) + u.length * r

def center (f : List I → ℝ) (a : ℝ) (w : List I) := f w - w.length*a

/-- Uniform response to a small common replacement. This condition
    concerns words, not a choice of state space or a decomposition. -/
structure Control (p : Law I) (f : List I → ℝ) : Prop where
  nil : f [] = 0
  sub : ∀ u v, f (u++v) ≤ f u + f v
  bias : ∃ L ≥ 0, ∀ w : List I, 0 < w.length → ∀ s : ℝ, f w + s ≤ -L →
    ∃ K ≥ 0, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1,
      Fourth (replaceLaw p w ht) (shifted f (t*s)) K

/-- A slack in the upper rate is preserved after a replacement
    because each block is left unchanged with probability 1-t. -/
theorem Control.slack (h : Control p f) (ha : 0 ≤ a) :
    Control p (center f a) where
  nil := by simp [center,h.nil]
  sub u v := by
    simp only [center,List.length_append,Nat.cast_add]
    linarith [h.sub u v]
  bias := by
    obtain ⟨L,hl,bias⟩ := h.bias
    refine ⟨L,hl,fun w len s low => ?_⟩
    obtain ⟨K,hk,v⟩ := bias w len (s - w.length*a) (by unfold center at low; linarith)
    refine ⟨K,hk,fun t ht => (v t ht).below (fun u => ?_)⟩
    simp only [shifted,center,join_length,Nat.cast_mul]
    have nn : 0 ≤ (u.length:ℝ) * w.length * a := by positivity
    linarith [mul_le_of_le_one_right nn ht.2.le]

theorem Control.raise (h : Control p (center f a)) (le : a ≤ b) :
    Control p (center f b) := by
  have eq : center f b = center (center f a) (b-a) := by
    funext u
    unfold center
    ring
  rw [eq]
  exact h.slack (sub_nonneg.mpr le)

theorem Control.op {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {T : I → V →L[ℝ] V} (inj : ∀ i, Function.Injective (T i))
    (h : Responsive p T) : Control p (fun w => height (prodOp T w)) where
  nil := by simp [height,prodOp]
  sub u v := by simpa [bill] using bill_sub inj 0 u v
  bias := by
    obtain ⟨L,hl,bias⟩ := h
    refine ⟨L,hl,fun w len s low => ?_⟩
    obtain ⟨K,hk,v⟩ := bias w len s low
    exact ⟨K,hk,fun t ht => (v t ht).below fun u => by simp [shifted,join_product,bill]⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### RateControl -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def logOp (T : I → V →L[ℝ] V) (w : List I) := height (prodOp T w)

def removeRate (T : I → V →L[ℝ] V) (a : ℝ) (i : I) := Real.exp (-a) • T i

omit [Fintype I] in
theorem adjusted_product (T : I → V →L[ℝ] V) (a : ℝ) (w : List I) :
    prodOp (removeRate T a) w = Real.exp (w.length*(-a)) • prodOp T w := by
  induction w with
  | nil => simp [prodOp]
  | cons i w ih =>
    rw [prodOp,ih,removeRate,smul_mul_assoc,mul_smul_comm,smul_smul,
      List.length_cons,Nat.cast_succ,add_mul,one_mul,Real.exp_add,prodOp]

variable [Nontrivial V]

omit [Fintype I] in
theorem adjusted_cost (inj : ∀ i, Function.Injective (T i)) (a : ℝ) :
    logOp (removeRate T a) = center (logOp T) a := by
  funext w
  simp only [center,logOp,height,adjusted_product,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr (inj_nonzero (prod_inj inj _))),Real.log_exp]
  ring

omit [Nontrivial V] in
theorem Law.avg_logOp (p : Law I) (T : I → V →L[ℝ] V) (n : ℕ) :
    p.avg n (logOp T) = logmean p T n :=
  operator_time p T height n

theorem Law.avg_center (p : Law I) (f : List I → ℝ) (a : ℝ) (n : ℕ) :
    p.avg n (center f a) = p.avg n f - n*a := by
  have e := p.avg_const n (n*a)
  rw [← e]
  simp only [avg,center,List.length_ofFn,mul_sub,sum_sub_distrib]

theorem control_at_rate [FiniteDimensional ℝ V] (p : Law I)
    (inj : ∀ i, Function.Injective (T i)) {a : ℝ} (h : exponent p T ≤ a) :
    Control p (center (logOp T) a) := by
  have hi (i : I) : Function.Injective (removeRate T a i) := by
    intro x y eq
    exact inj i (smul_right_injective _ (Real.exp_pos (-a)).ne' eq)
  have slow : NoGrowth p (removeRate T a) := by
    intro ε he
    obtain ⟨n,hn,k⟩ := finite_test p inj (show exponent p T < a+ε by linarith)
    refine ⟨n,hn,?_⟩
    change logmean p (removeRate T a) n < _
    rw [← Law.avg_logOp,adjusted_cost inj,Law.avg_center,Law.avg_logOp]
    linarith
  rw [← adjusted_cost inj]
  exact Control.op hi (response hi slow)

end Passage
end FlagRecovery.Barrier
end

/-! ### WordAlgebra -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

namespace Control
theorem add (x : Control p f) (y : Control p g) :
    Control p (fun w => f w + g w) where
  nil := by simp [x.nil,y.nil]
  sub u v := by linarith [x.sub u v,y.sub u v]
  bias := by
    obtain ⟨A,ha,l⟩ := x.bias
    obtain ⟨B,hb,r⟩ := y.bias
    refine ⟨A+B,by positivity,fun w len s low => ?_⟩
    let d := -A - f w
    obtain ⟨K,hk,h⟩ := l w len d (by unfold d; linarith)
    obtain ⟨L,hl,H⟩ := r w len (s-d) (by unfold d; linarith)
    refine ⟨8*K+8*L,by positivity,fun t ht =>
      (h t ht).combine (H t ht) (fun u => ?_)⟩
    refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    unfold shifted
    exact le_of_eq (by ring)

theorem sup (x : Control p f) (y : Control p g) :
    Control p (fun w => max (f w) (g w)) where
  nil := by simp [x.nil,y.nil]
  sub u v := max_le ((x.sub u v).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((y.sub u v).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  bias := by
    obtain ⟨A,ha,l⟩ := x.bias
    obtain ⟨B,hb,r⟩ := y.bias
    refine ⟨A+B,by positivity,fun w len s low => ?_⟩
    obtain ⟨K,hk,h⟩ := l w len s (by linarith [le_max_left (f w) (g w)])
    obtain ⟨L,hl,H⟩ := r w len s (by linarith [le_max_right (f w) (g w)])
    refine ⟨8*K+8*L,by positivity,fun t ht =>
      (h t ht).combine (H t ht) (fun u => ?_)⟩
    unfold shifted
    rw [max_add]
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
      ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))

theorem zero (p : Law I) : Control p (fun _ => 0) where
  nil := rfl
  sub _ _ := by simp
  bias := by
    refine ⟨0,le_rfl,fun w _ s low => ⟨0,le_rfl,fun t ht j => ?_⟩⟩
    have hs : s ≤ 0 := by linarith
    have nil (u : List (Fin w.length → I)) :
        cost4 (shifted (fun _ => 0) (t*s)) u = 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg u.length)
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le hs)
      simp [cost4,shifted,max_eq_right h]
    simp [funext nil,Law.avg_const]

theorem scale (x : Control p f) (ha : 0 ≤ a) : Control p (fun w => a * f w) := by
  rcases ha.eq_or_lt with eq|pos
  · subst a;simpa using zero p
  refine ⟨by simp [x.nil],fun u v => ?_,?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (x.sub _ _) ha
  obtain ⟨A,hA,l⟩ := x.bias
  refine ⟨a*A,?_,fun w len s low => ?_⟩
  · positivity
  obtain ⟨K,hk,h⟩ := l w len (s/a) (by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add,mul_div_cancel₀ _ pos.ne',mul_neg]
    exact low)
  refine ⟨a^4*K,by positivity,fun t ht => (h t ht).scale ha (fun u => ?_)⟩
  unfold shifted
  exact le_of_eq (by field_simp)

end Control

end Passage
end FlagRecovery.Barrier
end

/-! ### FourthAll -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

theorem Law.front_test (p : Law I) (f : List I → ℝ) {n m : ℕ} (h : n ≤ m) :
    p.avg n (cost4 f) ≤ p.avg m (cost4 (edge f)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Law.avg_append]
  apply p.avg_mono
  intro u _
  rw [← p.avg_const k (cost4 f u)]
  apply p.avg_mono
  intro v _
  have bound := edge_basic f (w := u++v) (u := u) (Or.inl ⟨v,rfl⟩)
  exact pow_le_pow_left₀ (le_max_right _ _) (bound.trans (le_max_left _ _)) 4

theorem Fourth.all_lengths {K : ℝ} (h : Fourth p f K) (hk : 0 ≤ K)
    (zero : f [] = 0) (sub : ∀ u v, f (u++v) ≤ f u + f v) (n : ℕ) :
    p.avg n (cost4 f) ≤ 16000*K*n^2 := by
  rcases n.eq_zero_or_pos with rfl|pos
  · simp [Law.avg_zero,cost4,zero]
  let j := (Nat.log 2 n).succ
  have h1 : n ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h2 : ((2^j:ℕ):ℝ) ≤ n*2 := by
    exact_mod_cast (show 2^j ≤ n*2 by
      rw [show j = Nat.log 2 n + 1 from rfl,pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 pos.ne'))
  refine (p.front_test f h1).trans (((h.maximal hk zero sub) j).trans ?_)
  linarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2) hk]

omit [Fintype I] in
theorem shifted_sub (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (a : ℝ) (u v : List (Fin k → I)) :
    shifted f a (u++v) ≤ shifted f a u + shifted f a v := by
  simp only [shifted,join_plus,List.length_append,Nat.cast_add]
  linarith [sub (joinBlocks u) (joinBlocks v)]

omit [Fintype I] in
theorem shifted_nil (hn : f [] = 0) (a : ℝ) :
    shifted (k := k) f a [] = 0 := by simp [shifted,joinBlocks,hn]

end Passage
end FlagRecovery.Barrier
end

/-! ### UpperRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- Rates are upper bounds. All functionals in an expression use
    the same letters, with no assumption of independence between them. -/
def UpperRate (p : Law I) (f : List I → ℝ) (a : ℝ) := Control p (center f a)

namespace UpperRate

theorem op {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V} (p : Law I)
    (inj : ∀ i, Function.Injective (T i)) :
    UpperRate p (logOp T) (exponent p T) := control_at_rate p inj le_rfl

theorem mono (h : UpperRate p f a) (le : a ≤ b) : UpperRate p f b :=
  Control.raise h le

theorem add (h : UpperRate p f a) (k : UpperRate p g b) :
    UpperRate p (fun w => f w + g w) (a+b) := by
  have eq : center (fun w => f w + g w) (a+b) =
      fun w => center f a w + center g b w := by
    funext w;unfold center;ring
  rw [UpperRate,eq]
  exact Control.add h k

theorem scale (h : UpperRate p f a) (hb : 0 ≤ b) :
    UpperRate p (fun w => b*f w) (b*a) := by
  have eq : center (fun w => b*f w) (b*a) = fun w => b * center f a w := by
    funext w;unfold center;ring
  rw [UpperRate,eq]
  exact Control.scale h hb

theorem sup (h : UpperRate p f a) (k : UpperRate p g b) :
    UpperRate p (fun w => max (f w) (g w)) (max a b) := by
  have eq : center (fun w => max (f w) (g w)) (max a b) =
      fun w => max (center f (max a b) w) (center g (max a b) w) := by
    funext w;simp only [center,sub_eq_add_neg,max_add_add_right]
  rw [UpperRate,eq]
  exact Control.sup (h.mono (le_max_left _ _)) (k.mono (le_max_right _ _))

theorem control (h : UpperRate p f a) (ha : a ≤ 0) : Control p f := by
  have eq : center f 0 = f := by funext w; simp [center]
  exact eq ▸ (show Control p (center f 0) from h.mono ha)

end UpperRate

end Passage
end FlagRecovery.Barrier
end

/-! ### ScalarControl -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] (p : Law I) (g : I → ℝ)

def wordSum (g : I → ℝ) (w : List I) := (w.map g).sum

def scalar (g : I → ℝ) (i : I) := Real.exp (g i) • (1 : ℝ →L[ℝ] ℝ)

omit [Fintype I] in
theorem scalar_inj (i) : Function.Injective (scalar g i) :=
  fun _ _ h => smul_right_injective _ (Real.exp_pos (g i)).ne' h

omit [Fintype I] in
theorem scalar_product (w : List I) :
    prodOp (scalar g) w = Real.exp (wordSum g w) • (1 : ℝ →L[ℝ] ℝ) := by
  induction w with
  | nil => simp [wordSum,prodOp]
  | cons i w ih =>
    rw [prodOp,ih,scalar,smul_mul_assoc,one_mul,smul_smul,← Real.exp_add]
    simp [wordSum,add_comm]

omit [Fintype I] in
theorem scalar_log : logOp (scalar g) = wordSum g := by
  funext w
  rw [logOp,height,scalar_product,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    norm_one,mul_one,Real.log_exp]

theorem avg_wordSum (n : ℕ) : p.avg n (wordSum g) = n*p.avg1 g := by
  induction n with
  | zero => simp [Law.avg_zero,wordSum]
  | succ n ih =>
    have t (i : I) (w) : wordSum g (i::w) = g i + wordSum g w := by simp [wordSum]
    rw [Law.avg_cons]
    simp only [t,Law.avg_add,Law.avg_const,ih,mul_add,sum_add_distrib,← sum_mul,
      p.total,one_mul,Nat.cast_succ]
    unfold Law.avg1
    ring

theorem scalar_rate : exponent p (scalar g) = p.avg1 g := by
  refine tendsto_nhds_unique (rate_limit (scalar_inj g)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← Law.avg_logOp,scalar_log,avg_wordSum,mul_div_cancel_left₀ _ (by positivity)]

theorem UpperRate.wordSum : UpperRate p (wordSum g) (p.avg1 g) := by
  simpa only [scalar_log,scalar_rate] using UpperRate.op p (scalar_inj g)

end Passage
end FlagRecovery.Barrier
end
