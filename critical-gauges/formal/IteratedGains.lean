import FirstHits

/-! ### GuardedFrontier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

variable {H : List I → ℝ}

theorem history_terminal (p : Law I) (H : List I → ℝ) (u : List I) (n : ℕ)
    {F : List I → ℝ} (nn : ∀ w, 0 ≤ F w)
    (high : ∀ w, w.length = n → 0 < H (u++w) → 1 ≤ F w) :
    (history p).live H n u ≤ p.avg n F := by
  let G := fun w => if 0 < H w then (1:ℝ) else 0
  have nn' (w) : 0 ≤ G w := by unfold G;split <;> simp
  have on (w) (h : 0 < H w) : 1 ≤ G w := by simp [G,h]
  refine (live_terminal _ H nn' on n u).trans ?_
  rw [at_word]
  apply p.avg_mono
  intro w hw
  unfold G
  split
  · exact high w hw ‹_›
  exact nn _

/-- Restrict the continuation estimate to surviving prefixes while
    bounding its nonnegative error with the unrestricted word law. -/
theorem frontier (p : Law I) (H G : List I → ℝ) {q : ℝ} (nn : ∀ w, 0 ≤ G w)
    (m n : ℕ) (u : List I)
    (le : ∀ v : List I, v.length = u.length+n → (history p).live H m v ≤ q + G v) :
    (history p).live H (n+m) u ≤ q * (history p).live H n u + (history p).atTime G n u := by
  induction n generalizing u with
  | zero =>
    by_cases pos : 0 < H u
    · simpa only [Nat.zero_add,Chain.live,if_pos pos,mul_one,Chain.time_zero] using
        le u (Nat.add_zero _).symm
    rw [Nat.zero_add]
    have miss (k : ℕ) : (history p).live H k u = 0 := by cases k <;> simp [Chain.live,pos]
    rw [miss,miss,mul_zero,zero_add]
    exact nn _
  | succ n ih =>
    rw [Nat.succ_add,Chain.time_succ]
    simp only [Chain.live]
    split
    next pos =>
      rw [← Chain.step_smul,← Chain.step_add]
      apply Chain.step_mono
      intro i
      refine ih (addLetter i u) (fun w hw => le w ?_)
      simp only [addLetter,List.length_append,List.length_singleton] at hw
      omega
    rw [mul_zero,zero_add]
    exact time_nonneg (history p) nn (n+1) u

theorem frontier_at_root {G : List I → ℝ} {q : ℝ} (nn : ∀ w, 0 ≤ G w)
    (m n : ℕ) (le : ∀ v : List I, v.length = n → (history p).live H m v ≤ q + G v) :
    (history p).live H (n+m) [] ≤ q * (history p).live H n [] + p.avg n G := by
  rw [← at_nil]
  exact frontier p H G nn m n [] (by simpa using le)

end Passage
end FlagRecovery.Barrier
end

/-! ### Untilt -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- At a fixed finite horizon the tilted sum depends continuously
    on the insertion parameter. Take the limit separately at each n. -/
theorem untilt (p : Law I) (w : List I) (f : List I → ℝ) (s M : ℝ) (n : ℕ)
    (h : ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (0:ℝ) 1,
      (replaceLaw p w ht).avg n (cost4 (shifted f (t*s))) ≤ M) :
    p.avg (n*w.length) (cost4 f) ≤ M := by
  classical
  let P := p.blocks w.length
  let g (i : Fin w.length → I) (t : ℝ) :=
    (1-t)*P.p i + t*(@ite ℝ (i = w.get) (Classical.propDecidable _) 1 0)
  let F (t : ℝ) := ∑ u : Fin n → Fin w.length → I,
    (∏ j, g (u j) t) * cost4 (shifted f (t*s)) (List.ofFn u)
  have hc : Continuous F := by
    unfold F g cost4 shifted
    fun_prop
  have eq : F 0 = p.avg (n*w.length) (cost4 f) := by
    rw [← p.avg_join]
    simp [F,g,P,cost4,shifted,Law.avg,Law.blocks]
  rw [← eq]
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
  refine le_trans (le_of_eq ?_) (h t ht)
  unfold F Law.avg
  refine sum_congr rfl (fun u _ => congrArg (· * _) ?_)
  change _ = ∏ j, (replaceLaw p w ht).p (u j)
  apply prod_congr rfl
  intro j _
  by_cases e : u j = w.get <;> simp [g,P,replaceLaw,Law.insert,e]

theorem Control.fourth (h : Control p f) :
    ∃ K ≥ 0, ∀ n : ℕ, p.avg n (cost4 f) ≤ K*(n:ℝ)^2 := by
  obtain ⟨i⟩ := p.has_letter
  obtain ⟨A,_,bias⟩ := h.bias
  let s := -A-f [i]
  obtain ⟨K,hk,tilt⟩ := bias [i] (by simp) s (by unfold s;linarith)
  refine ⟨16000*K,by positivity,fun n => ?_⟩
  simpa only [List.length_cons,List.length_nil,zero_add,mul_one] using
    untilt p [i] f s (16000*K*(n:ℝ)^2) n (fun t ht =>
      (tilt t ht).all_lengths hk (shifted_nil h.nil _) (shifted_sub h.sub _) n)

end Passage
end FlagRecovery.Barrier
end

/-! ### FrontierGain -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

/-- Conditional chance of exit is required only at prefixes of low cost. -/
theorem low_start (p : Law I) {H : List I → ℝ} {n : ℕ} {q z : ℝ}
    (hit : q ≤ p.avg n (event f (-z)))
    (u : List I) (ok : ∀ w : List I, w.length = n → f w ≤ -z → H (u++w) ≤ 0) :
    (history p).live H n u ≤ 1 - q := by
  let F := fun w => 1 - event f (-z) w
  have nn (w) : 0 ≤ F w := by unfold F event;split <;> simp
  have high (w : List I) (hw : w.length = n) (pos : 0 < H (u++w)) : 1 ≤ F w := by
    have bad : ¬f w ≤ -z := fun h => pos.not_ge (ok w hw h)
    simp [F,event,bad]
  refine (history_terminal p H u n nn high).trans ?_
  rw [show F = (fun w => 1 - event f (-z) w) from rfl,Law.avg_sub,Law.avg_const]
  exact sub_le_sub_left hit _

theorem start_price (p : Law I) {H : List I → ℝ} {n : ℕ} {q z : ℝ}
    (pq : 0 ≤ q) (pz : 0 < z) (hit : q ≤ p.avg n (event f (-z)))
    (ok : ∀ u w : List I, u.length = n → w.length = n →
      f u ≤ z/2 → f w ≤ -z → H (u++w) ≤ 0) (u : List I) (nu : u.length = n) :
    (history p).live H n u ≤ (1-q) + q/(z/2)^4 * cost4 f u := by
  by_cases small : f u ≤ z/2
  · exact (low_start p hit u fun w hw => ok u w nu hw small).trans
      (le_add_of_nonneg_right (by unfold cost4; positivity))
  have high : (z/2)^4 ≤ cost4 f u :=
    pow_le_pow_left₀ (half_pos pz).le ((le_of_not_ge small).trans (le_max_left _ _)) _
  have le := mul_le_mul_of_nonneg_left high (show 0 ≤ q / (z/2)^4 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at le
  exact ((history p).live_le H n u).trans (by linarith)

theorem frontier_gain (p : Law I) {H : List I → ℝ} {n : ℕ} {q z ε : ℝ}
    (pq : 0 ≤ q) (pz : 0 < z) (hit : q ≤ p.avg n (event f (-z)))
    (ok : ∀ u w : List I, u.length = n → w.length = n →
      f u ≤ z/2 → f w ≤ -z → H (u++w) ≤ 0)
    (cost : p.avg n (cost4 f) ≤ ε/2 * (z/2)^4)
    (survive : ε ≤ (history p).live H n []) :
    (history p).live H (n+n) [] + q * (ε/2) ≤ (history p).live H n [] := by
  let G := fun v => q / (z/2)^4 * cost4 f v
  have nn (w) : 0 ≤ G w := by unfold G cost4; positivity
  have c := frontier_at_root nn n n (start_price p pq pz hit ok)
  unfold G at c
  rw [Law.avg_smul] at c
  have le := mul_le_mul_of_nonneg_left cost (show 0 ≤ q/(z/2)^4 by positivity)
  rw [mul_left_comm,div_mul_cancel₀ _ (by positivity)] at le
  linarith [mul_le_mul_of_nonneg_left survive pq]

end Passage
end FlagRecovery.Barrier
end

/-! ### IteratedScale -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

/-- Positive part of the iterated logarithm, with no ambiguity at small x. -/
def loglog (x : ℝ) := Real.log (max 1 (Real.log (max 1 x)))

def wave (x : ℝ) := Real.sqrt x * Real.sqrt (loglog x)

theorem loglog_nonneg (x : ℝ) : 0 ≤ loglog x :=
  Real.log_nonneg (le_max_left _ _)

theorem loglog_mono : Monotone loglog := by
  intro x y le
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max le_rfl (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max le_rfl le)))

theorem wave_nonneg (x : ℝ) : 0 ≤ wave x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem wave_mono : Monotone wave := by
  intro x y le
  exact mul_le_mul (Real.sqrt_le_sqrt le) (Real.sqrt_le_sqrt (loglog_mono le))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem wave_large {x : ℝ} (h : Real.exp 1 ≤ x) :
    wave x = Real.sqrt x * Real.sqrt (Real.log (Real.log x)) := by
  have p : 1 ≤ x := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans h
  have u := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at u
  rw [wave,loglog,max_eq_right p,max_eq_right u]

theorem wave_sq {x : ℝ} (h : 0 ≤ x) : wave x ^ 2 = x * loglog x := by
  rw [wave,mul_pow,Real.sq_sqrt h,Real.sq_sqrt (loglog_nonneg _)]

theorem loglog_dyadic {x j : ℝ} (h : 2 ≤ j) (hx : 1 ≤ x)
    (le : Real.log x ≤ 2*j) : loglog x ≤ 2 * Real.log j := by
  rw [loglog,max_eq_right hx,← show (↑(2:ℕ):ℝ)=2 by norm_num,← Real.log_pow]
  have m : 0 < max 1 (Real.log x) := zero_lt_one.trans_le (le_max_left _ _)
  exact Real.log_le_log m (max_le (by nlinarith) (by nlinarith))

end Passage
end FlagRecovery.Barrier
end

/-! ### HarmonicGains -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

theorem unbounded_logs : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_step (j : ℕ) (hj : 0 < j) :
    Real.log (j+1:ℝ) - Real.log j ≤ 1 / j := by
  have p : 0 < (j:ℝ) := by positivity
  rw [← Real.log_div (by positivity) p.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by
    rw [add_div,div_self p.ne']
    ring)

/-- The harmonic sum is used through a logarithmic comparison only. -/
theorem no_harmonic_loss (s : ℕ → ℝ) (pos : ∀ j, 0 ≤ s j) {ε : ℝ} (he : 0 < ε)
    (drop : ∀ᶠ j : ℕ in atTop, s (j+1) + 1/(4*j) * (ε/2) ≤ s j) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and drop)
  let F := fun j : ℕ => s j + ε/8 * Real.log j
  have dec (j : ℕ) (hj : N ≤ j) : F (j+1) ≤ F j := by
    obtain ⟨pj,k⟩ := hN j hj
    have eq : 1/(4*(j:ℝ))*(ε/2) = ε/8*(1/j) := by ring
    rw [eq] at k
    unfold F
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (log_step _ pj) he.le]
  have le (j : ℕ) (hj : N ≤ j) : F j ≤ F N := by
    induction hj with
    | refl => exact le_rfl
    | step le ih => exact (dec _ le).trans ih
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop N).and
    (unbounded_logs.eventually (eventually_gt_atTop (F N/(ε/8))))).exists
  have v := (div_lt_iff₀' (by positivity : 0 < ε/8)).mp h
  exact v.not_ge ((le_add_of_nonneg_left (pos j)).trans (le j hj))

end Passage
end FlagRecovery.Barrier
end

/-! ### ModerateTimes -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

/-- n counts blocks. j will be the dyadic index, so the weight
    of a fresh success is bounded below by 1/(4j). -/
def depth (b : ℝ) (n j : ℕ) := b * Real.sqrt n * Real.sqrt (Real.log j)

theorem depth_sq (b : ℝ) (n j : ℕ) :
    depth b n j ^ 2 = b^2 * n * Real.log j := by
  rw [depth,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Real.log_natCast_nonneg _)]

theorem small_factor {C : ℝ} (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ 2*b ≤ 1 ∧ C*b^2 ≤ 1 := by
  let b := 1/(C+2)
  have u : 0 < b := by unfold b;positivity
  have v : (C+2)*b = 1 := by unfold b;field_simp
  refine ⟨b,u,by nlinarith,?_⟩
  have w : C*b ≤ 1 := by linarith
  have r : b ≤ 1 := by nlinarith
  rw [pow_two,← mul_assoc]
  exact mul_le_one₀ w u.le r

theorem dyadic_budget {C b : ℝ} (pb : 0 < b) (hb : 2*b ≤ 1) (hc : C*b^2 ≤ 1)
    (j : ℕ) (pj : 1 < j) :
    0 < depth b (2^j) j ∧ 2 * depth b (2^j) j < ((↑(2^j:ℕ)):ℝ) ∧
    1/(4*(j:ℝ)) ≤ Real.exp (-(C * depth b (2^j) j ^2 / (↑(2^j:ℕ):ℝ)))/4 := by
  let n : ℕ := 2^j
  have pn : 0 < (n:ℝ) := by unfold n;positivity
  have pj' : 1 < (j:ℝ) := by exact_mod_cast pj
  have lj := Real.log_pos pj'
  have low : Real.log j < n := (Real.log_le_sub_one_of_pos (by positivity)).trans_lt
    (lt_trans (by linarith : (j:ℝ)-1 < j) (by exact_mod_cast (Nat.lt_two_pow_self (n := j))))
  have d : 0 < depth b n j := by unfold depth;positivity
  refine ⟨d,?_,?_⟩
  · have bound : 2*depth b n j ≤ Real.sqrt n * Real.sqrt (Real.log j) := by
      unfold depth
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb) (Real.sqrt_nonneg _)
    refine bound.trans_lt ?_
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt lj.le low)
      (Real.sqrt_pos.mpr pn)) (Real.mul_self_sqrt pn.le)
  · have le : C * depth b n j ^2 / n ≤ Real.log j := by
      rw [depth_sq,div_le_iff₀ pn]
      linarith [mul_le_of_le_one_left (mul_pos pn lj).le hc]
    have k := Real.exp_le_exp.mpr (neg_le_neg le)
    rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans pj')] at k
    simpa only [one_div,mul_inv_rev,div_eq_mul_inv,one_mul] using
      (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 4))

end Passage
end FlagRecovery.Barrier
end

/-! ### DeepTrials -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

theorem depth_eventually {b : ℝ} (pb : 0 < b) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, D ≤ b * Real.sqrt (Real.log j) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp unbounded_logs).eventually
      (eventually_ge_atTop (D/b))] with j hj
  exact (div_le_iff₀' pb).mp hj

theorem depth_low {j : ℕ} {b D : ℝ} (le : D ≤ b * Real.sqrt (Real.log j)) :
    D * Real.sqrt (↑(2^j:ℕ)) ≤ depth b (2^j) j := by
  unfold depth
  rw [mul_right_comm b]
  exact mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _)

theorem depth_fixed {j : ℕ} {b A : ℝ} (pb : 0 < b)
    (le : 4*A ≤ b * Real.sqrt (Real.log j)) :
    A ≤ depth b (2^j) j / 4 := by
  have pn : 1 ≤ (↑(2^j:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by decide)
  have m : 1 ≤ Real.sqrt (↑(2^j:ℕ)) := by simpa using Real.sqrt_le_sqrt pn
  have v := le_mul_of_one_le_right
    (mul_nonneg pb.le (Real.sqrt_nonneg (Real.log j))) m
  unfold depth
  rw [mul_right_comm b]
  linarith

theorem depth_four {j k : ℕ} {ε K b : ℝ}
    (he : 0 < ε) (one : 1 ≤ b * Real.sqrt (Real.log j))
    (le : 32*K*(k:ℝ)^2/ε ≤ b * Real.sqrt (Real.log j)) :
    K * (↑(2^j*k:ℕ):ℝ)^2 ≤ ε/2 * (depth b (2^j) j / 2)^4 := by
  have l := (div_le_iff₀' he).mp (le.trans (le_self_pow₀ one (by decide : (4:ℕ) ≠ 0)))
  rw [depth,mul_right_comm b,Nat.cast_mul,mul_pow,div_pow,mul_pow]
  have eq : Real.sqrt (↑(2^j:ℕ)) ^ 4 = (↑(2^j:ℕ):ℝ)^2 := by
    rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [eq]
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (↑(2^j:ℕ):ℝ))]

end Passage
end FlagRecovery.Barrier
end

/-! ### BlockScale -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

theorem log_two_blocks (j k : ℕ) (hk : 0 < k) (kj : k ≤ j) :
    Real.log (2 * ((↑(2^j:ℕ)):ℝ) * k) ≤ 2*j := by
  have pk : 0 < (k:ℝ) := by positivity
  have le : (k:ℝ) ≤ j := by exact_mod_cast kj
  rw [Nat.cast_pow,Real.log_mul (by positivity) pk.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have two : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos pk,
    mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) two]

theorem block_scale {j k : ℕ} (hk : 0 < k) (hj : 2 ≤ j) (kj : k ≤ j) :
    wave (↑((2^j*k)+(2^j*k):ℕ)) ≤
      ((k:ℝ)+1)*Real.sqrt (↑(2^j:ℕ))*Real.sqrt (Real.log j) := by
  let n := (↑(2^j:ℕ):ℝ)
  have pn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.one_le_pow j 2 (by decide))
  have pk : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pj : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have big : 1 ≤ 2*n*k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) pn) pk
  have l := loglog_dyadic pj big (log_two_blocks j k hk kj)
  have eq : (↑((2^j*k)+(2^j*k):ℕ):ℝ) = 2*n*k := by
    rw [Nat.cast_add,Nat.cast_mul,two_mul,add_mul]
  have u := zero_le_one.trans pn
  have v := Real.log_natCast_nonneg j
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [wave_sq (zero_le_one.trans big),mul_pow,mul_pow,Real.sq_sqrt u,Real.sq_sqrt v]
  refine (mul_le_mul_of_nonneg_left l (zero_le_one.trans big)).trans ?_
  have t : 4*(k:ℝ) ≤ (k+1:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  linarith [mul_le_mul_of_nonneg_right t (mul_nonneg u v)]

end Passage
end FlagRecovery.Barrier
end

/-! ### DeepPassage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

def barrier (f : List I → ℝ) (c A : ℝ) (w : List I) :=
  f w + c * wave w.length + A

def Deep (p : Law I) (f : List I → ℝ) :=
  ∃ c > 0, ∀ A ε : ℝ, 0 < ε → ∃ n, (history p).live (barrier f c A) n [] < ε

omit [Fintype I] in
theorem one_deep_step (sub : ∀ u v, f (u++v) ≤ f u + f v)
    {j k : ℕ} (hk : 0 < k) (hj : 2 ≤ j) (kj : k ≤ j)
    {b A : ℝ} (pb : 0 < b) (hA : A ≤ depth b (2^j) j / 4)
    (u v : List I) (hu : u.length = 2^j*k) (hv : v.length = 2^j*k)
    (lo : f u ≤ depth b (2^j) j / 2) (gain : f v ≤ -depth b (2^j) j) :
    barrier f (b/(4*(k+1))) A (u++v) ≤ 0 := by
  have e : b/(4*((k:ℝ)+1))*(((k:ℝ)+1)*Real.sqrt (↑(2^j:ℕ))*Real.sqrt (Real.log j))
      = depth b (2^j) j / 4 := by
    unfold depth
    field_simp
  have th := mul_le_mul_of_nonneg_left (block_scale hk hj kj)
    (show 0 ≤ b/(4*((k:ℝ)+1)) by positivity)
  rw [e] at th
  rw [barrier,List.length_append,hu,hv]
  linarith [sub u v]

/-- A genuinely iterated-logarithmic, positive saving from a single
    finite certificate. No distributional limit theorem is used. -/
theorem Control.deep (h : Control p f) (neg : ∃ w, f w < 0) : Deep p f := by
  obtain ⟨k,hk,B,_,C,hc,W⟩ := h.window neg
  obtain ⟨b,pb,hb,cb⟩ := small_factor hc
  obtain ⟨K,_,four⟩ := h.fourth
  let c := b/(4*((k:ℝ)+1))
  refine ⟨c,by unfold c;positivity,fun A ε he => ?_⟩
  by_contra! bad
  let H := barrier f c A
  let s := fun j : ℕ => (history p).live H (2^j*k) []
  apply no_harmonic_loss s (fun _ => live_nonneg _ _ _ _) he
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 2,depth_eventually pb B,
    depth_eventually pb 1,depth_eventually pb (4*A),
    depth_eventually pb (32*K*(k:ℝ)^2/ε)] with j kj hj js one large cost
  obtain ⟨pz,high,lower⟩ := dyadic_budget pb hb cb j (by omega)
  have hit := lower.trans (W _ _ (depth_low js) high)
  have pay := (four _).trans (depth_four he one cost)
  have good := one_deep_step h.sub hk hj kj pb (depth_fixed pb large)
  have g := frontier_gain p (by positivity) pz hit good pay (bad (2^j*k))
  unfold s
  rw [pow_succ,Nat.mul_two,Nat.add_mul]
  exact g

end Passage
end FlagRecovery.Barrier
end
