import UpperControls
import ReplacementDrift
import PositiveWords
import Mathlib.Analysis.SpecificLimits.Basic
import OperatorGrowth
import MinimalOrbit
import IntegralCarrier

/-! ### Chronology -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

def addLetter (i : I) (w : List I) := w ++ [i]

omit [Fintype I] in
theorem letters_append (u v : List I) :
    Law.follow addLetter v u = u ++ v := by
  induction v generalizing u with
  | nil => simp [Law.follow]
  | cons i v ih => simp [Law.follow,ih,addLetter]

abbrev history (p : Law I) := p.run addLetter

theorem at_word (p : Law I) (f : List I → ℝ) (n : ℕ) (u : List I) :
    (history p).atTime f n u = p.avg n (fun w => f (u++w)) := by
  simp only [← Law.avg_run,history,letters_append]

theorem at_nil (p : Law I) (f : List I → ℝ) (n : ℕ) :
    (history p).atTime f n [] = p.avg n f := by simp [at_word]

theorem Law.avg_sub (p : Law I) (n : ℕ) (f g : List I → ℝ) :
    p.avg n (fun w => f w - g w) = p.avg n f - p.avg n g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem Law.compare_words (p q : Law I) (f : List I → ℝ) (n : ℕ) :
    (q.avg n f)^2 ≤ (p.expense q)^n * p.avg n (fun w => f w ^ 2) := by
  rw [← at_nil,← at_nil]
  exact p.compare_run q addLetter f n []

def event (f : List I → ℝ) (a : ℝ) (w : List I) : ℝ :=
  if f w ≤ a then 1 else 0

omit [Fintype I] in
theorem event_nonneg (f : List I → ℝ) (a) (w) : 0 ≤ event f a w := by
  unfold event;split <;> simp

omit [Fintype I] in
theorem event_square (f : List I → ℝ) (a) (w) :
    event f a w ^ 2 = event f a w := by
  unfold event;split <;> simp

theorem compare_hit (p : Law I) (f : List I → ℝ) (a : ℝ)
    (w : List I) (n : ℕ) {t B : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (cost : (n:ℝ)*t^2 ≤ B) :
    ((replaceLaw p w ht).avg n (fun u => event f a (joinBlocks u))) ^ 2 ≤
      Real.exp (B / (p.blocks w.length).p w.get) * p.avg (n*w.length) (event f a) := by
  have h := (p.blocks w.length).compare_words (replaceLaw p w ht)
    (fun u => event f a (joinBlocks u)) n
  simp only [event_square,Law.avg_join] at h
  refine h.trans (mul_le_mul_of_nonneg_right ((p.blocks w.length).price_bound w.get ht n cost) ?_)
  exact sum_nonneg fun i _ => mul_nonneg ((p.blocks _).pos i).le (event_nonneg _ _ _)

end Passage
end FlagRecovery.Barrier
end

/-! ### HalfProbability -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

theorem half_probability {q : Law (Fin k → I)} {n : ℕ} {z H s : ℝ}
    (pz : 0 < z) (high : z ≤ H+n*s)
    (small : q.avg n (cost4 (shifted f s)) ≤ z^4/2) :
    1/2 ≤ q.avg n (fun u => event f H (joinBlocks u)) := by
  have le (u : List (Fin k → I)) (hu : u.length = n) :
      z^4 * (1 - event f H (joinBlocks u)) ≤ cost4 (shifted f s) u := by
    unfold event cost4 shifted
    rw [hu]
    split
    · rw [sub_self,mul_zero]
      positivity
    next not_hit =>
      rw [sub_zero,mul_one]
      exact pow_le_pow_left₀ pz.le ((high.trans
        (add_le_add_left (le_of_not_ge not_hit) _)).trans (le_max_left _ _)) 4
  have low := (q.avg_mono le).trans small
  rw [Law.avg_smul,Law.avg_sub,Law.avg_const] at low
  apply le_of_mul_le_mul_left _ (pow_pos pz 4)
  linarith

theorem Control.half {s K : ℝ} (h : Control p f) (w : List I)
    (hk : 0 ≤ K) (u : ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1,
      Fourth (replaceLaw p w ht) (shifted f (t*s)) K)
    {n : ℕ} {t z H : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (pz : 0 < z) (high : z ≤ H+n*(t*s)) (budget : 32000*K*n^2 ≤ z^4) :
    1/2 ≤ (replaceLaw p w ht).avg n (fun v => event f H (joinBlocks v)) := by
  have k := (u t ht).all_lengths hk (shifted_nil h.nil _) (shifted_sub h.sub _) n
  exact half_probability pz high (by linarith)

theorem exists_hit {p : Law I} {H : ℝ} {n : ℕ}
    (h : 0 < p.avg n (event f H)) : ∃ u, u.length = n ∧ f u ≤ H := by
  by_contra! bad
  have e : p.avg n (event f H) = 0 := by
    unfold Law.avg
    exact sum_eq_zero fun i _ => by simp [event,not_le.mpr (bad _ List.length_ofFn)]
  exact h.ne e.symm

end Passage
end FlagRecovery.Barrier
end

/-! ### SavingWord -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- Repeat the same word. No length has to be chosen uniformly
    over all possible saving words. -/
theorem Control.amplify (h : Control p f) (neg : ∃ u, f u < 0) (A : ℝ) :
    ∃ w, 0 < w.length ∧ f w + 1 ≤ -A := by
  obtain ⟨u,hu⟩ := neg
  have hu' : 0 < u.length := by
    by_contra! impossible
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp impossible),h.nil] at hu
    exact lt_irrefl _ hu
  have m (j : ℕ) : ∃ w, 0 < w.length ∧ f w ≤ ((j:ℝ)+1)*f u := by
    induction j with
    | zero => exact ⟨u,hu',by simp⟩
    | succ j ih =>
      obtain ⟨w,pw,k⟩ := ih
      refine ⟨w++u,by rw [List.length_append];omega,(h.sub _ _).trans ?_⟩
      rw [Nat.cast_succ]; linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((A+1)/(-f u))
  obtain ⟨w,pw,k⟩ := m j
  exact ⟨w,pw,by linarith [(div_lt_iff₀ (neg_pos.mpr hu)).mp hj]⟩

theorem Control.powered (h : Control p f) (neg : ∃ u, f u < 0) :
    ∃ w : List I, 0 < w.length ∧ ∃ K ≥ 0, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1,
      Fourth (replaceLaw p w ht) (shifted f (t*1)) K := by
  obtain ⟨A,_,low⟩ := h.bias
  obtain ⟨w,pw,k⟩ := h.amplify neg A
  exact ⟨w,pw,low _ pw _ k⟩

theorem large_constant {K : ℝ} (hk : 0 ≤ K) :
    ∃ B ≥ 1, 32000*K ≤ B^4 := by
  let B := 32000*K+1
  have e : 1 ≤ B := by unfold B;linarith
  refine ⟨B,e,le_trans (by unfold B;linarith : 32000*K ≤ B) ?_⟩
  exact le_self_pow₀ e (by decide : 4 ≠ (0:ℕ))

end Passage
end FlagRecovery.Barrier
end

/-! ### LiveRestart -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {S I : Type*} [Fintype I] (P : Chain S I) (H : S → ℝ)

theorem live_later {m n : ℕ} (le : m ≤ n) (s : S) :
    P.live H n s ≤ P.live H m s := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => exact (live_decreases _ _ _ _).trans ih

/-- Each surviving prefix may need a different attempt length.
    Only the frontier at a fixed time is finite. -/
theorem live_restart {q : ℝ} (low : ∀ s, ∃ j, P.live H j s ≤ q)
    (n : ℕ) (s : S) : ∃ m, P.live H m s ≤ q * P.live H n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : 0 < H s
    · simpa only [Chain.live,if_pos hs,mul_one] using low s
    exact ⟨0,by simp [Chain.live,hs]⟩
  | succ n ih =>
    choose j hj using fun i => ih (P.move s i)
    let M := ∑ i, j i
    refine ⟨M+1,?_⟩
    simp only [Chain.live]
    split
    · rw [← P.step_smul]
      refine P.step_mono (fun i => le_trans ?_ (hj i))
      exact live_later P H (single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
        (mem_univ i)) _
    simp

theorem eventual_exit {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (low : ∀ s, ∃ j, P.live H j s ≤ q) (s : S) {ε : ℝ} (he : 0 < ε) :
    ∃ n, P.live H n s < ε := by
  have hit (k : ℕ) : ∃ n, P.live H n s ≤ q^k := by
    induction k with
    | zero => exact ⟨0,(P.live_le H _ s).trans_eq (pow_zero _).symm⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm⟩ := live_restart P H low n s
      exact ⟨m,hm.trans ((mul_le_mul_of_nonneg_left hn hq).trans_eq (pow_succ' q k).symm)⟩
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds he)).exists
  obtain ⟨n,hn⟩ := hit k
  exact ⟨n,hn.trans_lt hk⟩

theorem live_terminal {G : S → ℝ} (nn : ∀ s, 0 ≤ G s)
    (on : ∀ s, 0 < H s → 1 ≤ G s) (n : ℕ) (s : S) :
    P.live H n s ≤ P.atTime G n s := by
  induction n generalizing s with
  | zero =>
    simp only [Chain.live,Chain.time_zero]
    split
    · exact on s ‹_›
    exact nn _
  | succ n ih =>
    simp only [Chain.live]
    split
    · exact P.step_mono (fun i => ih _)
    exact time_nonneg _ nn _ _

end Passage
end FlagRecovery.Barrier
end

/-! ### SavingWindow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

theorem price_to_lower {x a P : ℝ} (hx : 1/2 ≤ x) (h : x^2 ≤ Real.exp a * P) :
    Real.exp (-a)/4 ≤ P := by
  rw [Real.exp_neg,← one_div,div_right_comm]
  apply (div_le_iff₀' (Real.exp_pos _)).mpr
  exact le_trans (by nlinarith : (1:ℝ)/4 ≤ x^2) h

/-- Every moderate deviation in one interval of square-root to linear
    size has a Gaussian lower bound. k is fixed once, before n and z. -/
theorem Control.window (h : Control p f) (neg : ∃ u, f u < 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ B ≥ 1, ∃ C > 0, ∀ n : ℕ, ∀ z : ℝ,
      B*Real.sqrt n ≤ z → 2*z < n →
      Real.exp (-(C*z^2/n))/4 ≤ p.avg (n*k) (event f (-z)) := by
  obtain ⟨w,len,K,hk,four⟩ := h.powered neg
  obtain ⟨B,hb,bound⟩ := large_constant hk
  let a := (p.blocks w.length).p w.get
  have pa : 0 < a := (p.blocks _).pos _
  refine ⟨w.length,len,B,hb,4/a,by positivity,fun n z low high => ?_⟩
  have pb := zero_lt_one.trans_le hb
  have pn : 0 < (n:ℝ) := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    ((mul_nonneg pb.le (Real.sqrt_nonneg _)).trans low)).trans_lt high
  have pz := (mul_pos pb (Real.sqrt_pos.mpr pn)).trans_le low
  let t := 2*z/n
  have ht : t ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (by positivity) pn,(div_lt_one₀ pn).mpr high⟩
  have budget : 32000*K*n^2 ≤ z^4 := by
    refine le_trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _)) ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) low 4)
    rw [mul_pow,show Real.sqrt n ^ 4 = (n:ℝ)^2 by
      rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt pn.le]]
  have used : (n:ℝ)*t = 2*z := mul_div_cancel₀ _ pn.ne'
  have half := h.half w hk four ht pz (H := -z) (by linarith) budget
  have cost : (n:ℝ)*t^2 = 4*z^2/n := by unfold t;field_simp;norm_num
  have k := price_to_lower half (compare_hit p f (-z) w n ht cost.le)
  have rew : 4*z^2/n/a = 4/a*z^2/n := by ring
  rw [rew] at k
  exact k

end Passage
end FlagRecovery.Barrier
end

/-! ### UniformHit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- A lower bound independent of the target level. -/
theorem Control.uniform_hit (h : Control p f) (neg : ∃ w, f w < 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ L : ℝ, ∃ n : ℕ, δ ≤ p.avg n (event f L) := by
  obtain ⟨k,_,B,hb,C,hc,win⟩ := h.window neg
  refine ⟨Real.exp (-(C*B^2))/4,by positivity,?_,fun L => ?_⟩
  · have u := Real.exp_le_one_iff.mpr (show -(C*B^2) ≤ 0 by
      exact neg_nonpos.mpr (by positivity))
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*B) (-L))
  have mm := max_lt_iff.mp hm
  have m0 : 0 < (m:ℝ) := by linarith [mm.1]
  have low : B*Real.sqrt (↑(m^2)) ≤ B*(m:ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq m0.le]
  have high : 2*(B*(m:ℝ)) < (↑(m^2):ℝ) := by
    rw [Nat.cast_pow,← mul_assoc,pow_two]
    exact mul_lt_mul_of_pos_right mm.1 m0
  have c := win _ _ low high
  have eq : C*(B*(m:ℝ))^2/(↑(m^2):ℝ) = C*B^2 := by push_cast;field_simp
  rw [eq] at c
  have le : -(B*(m:ℝ)) ≤ L := by linarith [le_mul_of_one_le_left m0.le hb,mm.2]
  refine ⟨m^2*k,c.trans (p.avg_mono (fun w _ => ?_))⟩
  unfold event
  split
  next small => rw [if_pos (small.trans le)]
  split <;> simp

theorem Control.passage (h : Control p f) (neg : ∃ w, f w < 0)
    (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, (history p).live (fun w => f w-L) n [] < ε := by
  obtain ⟨δ,d0,d1,hit⟩ := h.uniform_hit neg
  refine eventual_exit _ _ (sub_nonneg.mpr d1) (by linarith) (fun u => ?_) [] he
  obtain ⟨n,low⟩ := hit (L-f u)
  let G := fun w => 1 - event f L w
  have nn (w) : 0 ≤ G w := by unfold G event;split <;> simp
  have on (w) (hw : 0 < f w-L) : 1 ≤ G w := by
    simp [G,event,not_le.mpr (sub_pos.mp hw)]
  refine ⟨n,(live_terminal _ _ nn on n u).trans ?_⟩
  rw [at_word]
  unfold G
  rw [Law.avg_sub,Law.avg_const]
  refine sub_le_sub_left (low.trans (p.avg_mono (fun v _ => ?_))) _
  unfold event
  split
  next small => rw [if_pos (show f (u++v) ≤ L by linarith [h.sub u v])]
  split <;> simp

end Passage
end FlagRecovery.Barrier
end

/-! ### StrictRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

theorem Law.has_letter (p : Law I) : Nonempty I := by
  by_contra! empty
  have h := p.total
  simp at h

theorem square_budget {K B : ℝ} (hk : 32000*K ≤ B^4) (m : ℕ) :
    32000*K*((↑(m^2):ℝ))^2 ≤ (B*(m:ℝ))^4 := by
  rw [mul_pow,Nat.cast_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

/-- Strictly negative upper rate supplies a saving word automatically. -/
theorem UpperRate.strict (h : UpperRate p f a) (ha : a < 0) : ∃ w, f w < 0 := by
  obtain ⟨i⟩ := p.has_letter
  have x : Control p (center f a) := h
  obtain ⟨L,_,low⟩ := x.bias
  let s := -L - center f a [i]
  obtain ⟨K,hk,u⟩ := low [i] (by simp) s (by unfold s;linarith)
  obtain ⟨B,hb,bound⟩ := large_constant hk
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 ((B-s)/(-a)))
  have mm := max_lt_iff.mp hm
  have m0 := zero_lt_one.trans mm.1
  have budget := square_budget bound m
  have ht : 1/(m:ℝ) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one₀ m0).mpr mm.1⟩
  have eq : ((↑(m^2):ℝ))*(1/(m:ℝ)*s) = (m:ℝ)*s := by push_cast;field_simp
  have high : B*(m:ℝ) ≤ (B-s)*(m:ℝ) + (↑(m^2):ℝ)*(1/(m:ℝ)*s) := by rw [eq];linarith
  have pb := zero_lt_one.trans_le hb
  have k := x.half [i] hk u ht (mul_pos pb m0) high budget
  obtain ⟨w,len,hw⟩ := exists_hit (f := fun w => center f a (joinBlocks w))
    (H := (B-s)*m) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) k)
  refine ⟨joinBlocks w,?_⟩
  have v := mul_lt_mul_of_pos_right ((div_lt_iff₀ (neg_pos.mpr ha)).mp mm.2) m0
  change f (joinBlocks w) - ↑(joinBlocks w).length*a ≤ _ at hw
  rw [join_length,len,show m^2 * [i].length = m^2 from Nat.mul_one _,Nat.cast_pow] at hw
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### WordCriterion -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def Crosses (p : Law I) (T : I → V →L[ℝ] V) :=
  ∀ l ε : ℝ, 0 < l → 0 < ε →
    ∃ n, (opChain p T).live (fun B => ‖B‖ - l) n 1 < ε

theorem Law.live_map {X Y : Type*} (p : Law I)
    (F : I → X → X) (G : I → Y → Y) (π : X → Y)
    (move : ∀ x i, π (F i x) = G i (π x))
    {H : X → ℝ} {K : Y → ℝ} (same : ∀ x, 0 < H x ↔ 0 < K (π x))
    (n : ℕ) (x : X) :
    (p.run F).live H n x = (p.run G).live K n (π x) := by
  induction n generalizing x with
  | zero => simp only [Chain.live,same]
  | succ n ih =>
    simp only [Chain.live,same]
    split
    · exact sum_congr rfl (fun i _ => congrArg (p.p i * ·)
        (by simpa only [move] using ih (F i x)))
    rfl

theorem Control.crosses [Nontrivial V] (inj : ∀ i, Function.Injective (T i))
    (h : Control p (logOp T)) (neg : ∃ w, logOp T w < 0) :
    Crosses p T := by
  intro l ε hl he
  obtain ⟨n,hn⟩ := h.passage neg (Real.log l) he
  have move (w : List I) (i : I) :
      prodOp T (addLetter i w) = T i * prodOp T w := snoc _ _ _
  have same (w) : 0 < logOp T w - Real.log l ↔ 0 < ‖prodOp T w‖ - l := by
    rw [sub_pos,sub_pos,logOp,height,
      Real.log_lt_log_iff hl (norm_pos_iff.mpr (inj_nonzero (prod_inj inj w)))]
  refine ⟨n,?_⟩
  rw [p.live_map addLetter (fun i B => T i * B) (prodOp T) move
    (K := fun B => ‖B‖-l) same] at hn
  exact hn

theorem Crosses.saving (h : Crosses p T) : ∃ w, ‖prodOp T w‖ < 1 := by
  by_contra! bad
  have all (n : ℕ) (w : List I) :
      (opChain p T).live (fun B => ‖B‖-1/2) n (prodOp T w) = 1 := by
    induction n generalizing w with
    | zero => simp only [Chain.live,if_pos (show 0 < ‖prodOp T w‖-1/2 by linarith [bad w])]
    | succ n ih =>
      simp only [Chain.live,if_pos (show 0 < ‖prodOp T w‖-1/2 by linarith [bad w])]
      refine Eq.trans ?_ p.total
      exact sum_congr rfl (fun i _ => by
        have k := ih (w++[i])
        rw [snoc] at k
        exact (congrArg (p.p i * ·) k).trans (mul_one _))
  obtain ⟨n,hn⟩ := h _ 1 (by norm_num : (0:ℝ) < 1/2) one_pos
  exact hn.ne (all n [])

theorem one_word [FiniteDimensional ℝ V] [Nontrivial V]
    (inj : ∀ i, Function.Injective (T i)) (rate : exponent p T ≤ 0) :
    Crosses p T ↔ ∃ w, ‖prodOp T w‖ < 1 := by
  refine ⟨Crosses.saving,fun ⟨w,neg⟩ =>
    ((UpperRate.op p inj).control rate).crosses inj ⟨w,?_⟩⟩
  exact Real.log_neg (norm_pos_iff.mpr (inj_nonzero (prod_inj inj w))) neg

end Passage
end FlagRecovery.Barrier
end

/-! ### CylinderCost -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

/-- Composition in cylinder order. -/
def cylinder (A : I → E →L[ℝ] E) (w : List I) := (w.map A).prod

omit [Fintype I] in
theorem cylinder_snoc (A : I → E →L[ℝ] E) (w : List I) (i : I) :
    cylinder A (w++[i]) = cylinder A w * A i := by simp [cylinder]

theorem Law.weight_snoc (p : Law I) (w : List I) (i : I) :
    p.weight (w++[i]) = p.weight w*p.p i := by
  induction w with
  | nil => simp [weight]
  | cons j w ih => simp [weight,ih,mul_assoc]

theorem cylinder_pull (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (w : List I) :
    pull r (cylinder A w) = p.weight w • prodOp (weighted p A r) w := by
  induction w using List.reverseRecOn with
  | nil => simp [cylinder,pull_one,Law.weight,prodOp]
  | append_singleton w i ih =>
    rw [cylinder_snoc,Law.weight_snoc,snoc]
    exact weighted_step p A i ih

theorem operator_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (ha : 0 < a) (D : V →L[ℝ] V) : ‖a • D‖ = a*‖D‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]

theorem cylinder_norm (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (w : List I) :
    ‖pull r (cylinder A w)‖ = p.weight w * ‖prodOp (weighted p A r) w‖ := by
  rw [cylinder_pull p]
  exact operator_scale (p.weight_pos w) _

theorem saving_iff (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (w : List I) :
    ‖pull r (cylinder A w)‖ < p.weight w ↔ ‖prodOp (weighted p A r) w‖ < 1 := by
  rw [cylinder_norm p]
  conv_lhs => rhs;rw [← mul_one (p.weight w)]
  exact mul_lt_mul_iff_right₀ (p.weight_pos w)

def threshold (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) :=
  exponent p (fun i => pull r (A i)) + p.entropy

def Savings (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) : Prop :=
  threshold p A r < 0 ∨
    (threshold p A r = 0 ∧ ∃ w, ‖pull r (cylinder A w)‖ < p.weight w)

theorem weighted_rate [FiniteDimensional ℝ E] [Nontrivial (Form E r)] (p : Law I)
    (onto : ∀ i, Function.Surjective (A i)) :
    exponent p (weighted p A r) = threshold p A r := by
  letI := form_finite (E := E) r
  exact rate_rescale p (T := fun i => pull r (A i)) (fun i => pull_injective r (onto i))

end Passage
end FlagRecovery.Barrier
end

/-! ### SavingCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

/-- The finite covering test requires just the original weights, the
    exterior rate and, at equality, one saving cylinder. -/
theorem Savings.crosses (test : Savings p A r)
    (onto : ∀ i, Function.Surjective (A i)) :
    Crosses p (weighted p A r) := by
  letI := form_finite (E := E) r
  rcases subsingleton_or_nontrivial (Form E r) with sub|nt
  · intro l ε hl he
    have zero : (1 : Form E r →L[ℝ] Form E r) = 0 :=
      ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    exact ⟨0,by simp [Chain.live,zero,hl.not_gt,he]⟩
  have inj := weighted_inj p onto r
  have eq := weighted_rate (r := r) p onto
  rcases test with lo|⟨level,w,better⟩
  · have h := UpperRate.op p inj
    have rate := eq.trans_lt lo
    exact (h.control rate.le).crosses inj (h.strict rate)
  · exact (one_word inj (eq.trans level).le).mpr ⟨w,(saving_iff _ _ _ _).mp better⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {b : I → E}

/-- No contraction, separation, semisimplicity or irreducibility of
    the letter maps is needed for a given stationary probability. -/
theorem Stationary.saving_carrier (stat : Stationary μ p A b)
    (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i)) (test : Savings p A r) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      μ (⋃ j, X j)ᶜ = 0 ∧ hausdorffMeasure (r:ℝ) (⋃ j, X j) = 0 :=
  (stat.cheap (test.crosses onto)).carrier hr

end Passage
end FlagRecovery.Barrier
end

/-! ### SavingObservations -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Address

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (p : Measure I) [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i})

theorem series_saving_carrier
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    {r : ℕ} (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i))
    (test : Savings (law p hp) A r) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))) (⋃ j, X j)ᶜ = 0 ∧
        hausdorffMeasure (r:ℝ) (⋃ j, X j) = 0 := by
  obtain ⟨hμ,stat⟩ := series_stationary p (A := fun i => (A i).toLinearMap)
    b ha ha' small
  exact Stationary.saving_carrier (p := law p hp) (A := A) (b := b)
    stat hr onto test

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]

/-- Actual affine series, arbitrary translations, all locally Lipschitz
    observations into the critical dimension. -/
theorem saving_observation
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    {r : ℕ} (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i))
    (test : Savings (law p hp) A r)
    (f : E → F) (hf : LocallyLipschitz f) (dim : Module.finrank ℝ F = r)
    (ν : Measure F) [ν.IsAddHaarMeasure] :
    ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))).map f ⟂ₘ ν := by
  obtain ⟨X,comp,full,null⟩ := series_saving_carrier p hp A b ha ha' small hr onto test
  exact volume_image comp full null hf dim ν

/-- The critical distance law is carried by a set of zero length for every prescribed centre.
    This includes the nonpositive rate regime with one saving word. -/
theorem saving_distance
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    (onto : ∀ i, Function.Surjective (A i))
    (test : Savings (law p hp) A 1)
    (y : E) :
    ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))).map
      (fun x => dist x y) ⟂ₘ volume := by
  have lip : LipschitzWith 1 (fun x => dist x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le x z y
  exact saving_observation p hp A b ha ha' small (r := 1) one_pos onto test
    (fun x => dist x y) lip.locallyLipschitz
    (by simp) volume

end Passage
end FlagRecovery.Barrier
end
