import PositiveWords
import PersistentDirections
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import FiniteGeometry
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! ### EscapeWindow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I] (P : Chain S I)

theorem live_antitone (H : S → ℝ) (s : S) {n m : ℕ} (hn : n ≤ m) :
    P.live H m s ≤ P.live H n s := by
  exact antitone_nat_of_succ_le (f := fun k => P.live H k s)
    (fun k => live_decreases P H k s) hn

theorem live_stop (H : S → ℝ) {s : S} (hs : H s ≤ 0) (n : ℕ) :
    P.live H n s = 0 := by
  cases n <;> simp only [Chain.live,if_neg (not_lt.mpr hs)]

theorem live_join {A : S → Prop} (valid : ∀ s, A s → ∀ i, A (P.move s i))
    {C : ℝ} (H : S → ℝ) (n : ℕ) (cap : ∀ s, A s → P.live H n s ≤ C)
    (b : ℕ) (s : S) (hs : A s) :
    P.live H (n+b) s ≤ C * P.live H b s := by
  induction b generalizing s with
  | zero =>
    by_cases h : 0 < H s
    · simpa only [Nat.add_zero,Chain.live,if_pos h,mul_one] using cap s hs
    simp only [live_stop P H (le_of_not_gt h),mul_zero,le_refl]
  | succ b ih =>
    by_cases h : 0 < H s
    · simp only [Chain.live,if_pos h]
      rw [← Chain.step_smul]
      exact P.step_mono (fun i => ih _ (valid s hs i))
    simp only [live_stop P H (le_of_not_gt h),mul_zero,le_refl]

theorem live_geometric {A : S → Prop} (valid : ∀ s, A s → ∀ i, A (P.move s i))
    {c : ℝ} (hc : 0 ≤ c) (H : S → ℝ) (b : ℕ)
    (cap : ∀ s, A s → P.live H b s ≤ c)
    (k : ℕ) (s : S) (hs : A s) :
    P.live H (k*b) s ≤ c^k := by
  induction k generalizing s with
  | zero => rw [pow_zero]; exact P.live_le _ _ _
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (live_join P valid H (k*b) ih b s hs).trans
      (mul_le_mul_of_nonneg_left (cap _ hs) (pow_nonneg hc _))

theorem miss_word (p : Law I) (f : I → S → S) (H : S → ℝ) (s : S)
    (w : List I) (h : H (Law.follow f w s) ≤ 0) :
    (p.run f).live H w.length s ≤ 1-p.weight w := by
  induction w generalizing s with
  | nil =>
    change H s ≤ 0 at h
    rw [Law.weight,sub_self,live_stop _ H h]
  | cons i w ih =>
    have hit := ih (f i s) h
    let P := p.run f
    let D := fun x => 1-P.live H w.length x
    have pos (x : S) : 0 ≤ D x := sub_nonneg.mpr (P.live_le _ _ _)
    have charge : p.p i * p.weight w ≤ P.step D s := by
      refine (mul_le_mul_of_nonneg_left (show p.weight w ≤ D (f i s) from
        le_sub_comm.mp hit) (p.pos i).le).trans ?_
      exact single_le_sum (f := fun j => p.p j * D (f j s))
        (fun j _ => mul_nonneg (p.pos j).le (pos _)) (mem_univ i)
    unfold D at charge
    rw [Chain.step_sub (f := fun _ => 1), Chain.step_const] at charge
    rw [List.length_cons,Law.weight]
    apply le_trans _ (le_sub_comm.mp charge)
    simp only [Chain.live]
    split
    · exact le_rfl
    exact sum_nonneg fun j _ => mul_nonneg (p.pos j).le (live_nonneg _ _ _ _)

end Passage
end FlagRecovery.Barrier
end

/-! ### SustainedGrowth -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

theorem to_log {x : V} (hx : x ≠ 0) {a : ℝ} (ha : 0 < a)
    {B : ℝ} (buffer : -Real.log a ≤ B) (n : ℕ) (y : V) :
    lasts p T (‖x‖⁻¹ • y) a n ≤
      (vectors p T).live (fun t => height t - (height x-B)) n y := by
  have test (v : V) (hv : 0 < ‖‖x‖⁻¹ • v‖ - a) :
      0 < height v - (height x-B) := by
    have k := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k)] at hv
    have l := (lt_inv_mul_iff₀ k).mp (sub_pos.mp hv)
    have g := Real.log_lt_log (mul_pos k ha) l
    rw [Real.log_mul k.ne' ha.ne'] at g
    unfold height
    linarith
  unfold lasts
  induction n generalizing y with
  | zero =>
    by_cases h : 0 < ‖‖x‖⁻¹ • y‖ - a
    · simp only [Chain.live,if_pos h,if_pos (test y h),le_refl]
    rw [live_stop _ _ (s := ‖x‖⁻¹ • y) (by exact le_of_not_gt h)]
    exact live_nonneg _ _ _ _
  | succ n ih =>
    by_cases h : 0 < ‖‖x‖⁻¹ • y‖ - a
    · simp only [Chain.live,if_pos h,if_pos (test y h),Chain.step,vectors,Law.run,map_smul]
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (ih _) (p.pos i).le
    rw [live_stop _ _ (s := ‖x‖⁻¹ • y) (by exact le_of_not_gt h)]
    exact live_nonneg _ _ _ _

theorem sustained [Nontrivial V] [FiniteDimensional ℝ V] (hs : StrongAction T)
    (inj : ∀ i, Function.Injective (T i))
    {α l : ℝ} (hα : 0 < α) (hl : 0 < l)
    (live : ∀ n, α ≤ (opChain p T).live (fun B => ‖B‖ - l) n 1) :
    ∃ q B J, Sustained (vectors p T) height (· ≠ 0) q B J := by
  obtain ⟨r,hr,pos⟩ := all_directions hs inj hα hl live
  obtain ⟨J,hJ,jump⟩ := height_lower inj
  refine ⟨r,|Real.log r|+1,J,hr,by positivity,hJ,preserves inj,jump,?_⟩
  intro x hx n
  exact (pos _ (normalize hx) n).trans (to_log hx hr
    ((neg_le_abs _).trans (le_add_of_nonneg_right one_pos.le)) n x)

end Passage
end FlagRecovery.Barrier
end

/-! ### Upside -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I] (P : Chain S I)

def surplus (H : S → ℝ) (u : ℝ) (s : S) := max (H s-u) 0

def between (H : S → ℝ) (l r : ℝ) (s : S) := min (H s-l) (r-H s)

theorem upper_pay (H : S → ℝ) (u : ℝ) {R : ℝ} (n : ℕ) (s : S) :
    R * P.live (fun t => H t - (u+R)) n s ≤ P.atTime (surplus H u) n s := by
  have nn := time_nonneg P (F := surplus H u) (fun _ => le_max_right _ _) n s
  induction n generalizing s with
  | zero =>
    simp only [Chain.live,Chain.time_zero,surplus]
    split
    next h => rw [mul_one]; exact le_max_of_le_left (by linarith)
    next => rw [mul_zero]; exact le_max_right _ _
  | succ n ih =>
    simp only [Chain.live]
    split
    · rw [← Chain.step_smul,Chain.time_succ]
      exact P.step_mono (fun i => ih _ (time_nonneg _ (F := surplus H u)
        (fun _ => le_max_right _ _) _ _))
    · rw [mul_zero]; exact nn

variable {P} {H : S → ℝ} {A : S → Prop} {q B J : ℝ}

namespace Sustained

variable (h : Sustained P H A q B J)

include h

/-- Compare staying above the lower barrier with staying inside the strip.
    Their difference pays for the paths that exit at the upper end. -/
theorem upside (u : ℝ) {R : ℝ} (hr : 0 < R) (n : ℕ) (s : S) (hs : A s) :
    R*q * (P.live (fun t => H t - (u-B)) n s -
      P.live (between H (u-B) (u+R+B)) n s) ≤
        P.atTime (surplus H u) n s := by
  have hq := h.prob
  have stop (k : ℕ) (x : S) (hx : A x) (high : u+R+B ≤ H x) :
      R*q ≤ P.atTime (surplus H u) k x := by
    have stay := h.stays x hx k
    have lt : q ≤ P.live (fun t => H t - (u+R)) k x :=
      stay.trans (live_mono _ (fun t ht => by linarith) _ _)
    exact (mul_le_mul_of_nonneg_left lt hr.le).trans (upper_pay P H u k x)
  let L := fun t => H t - (u-B)
  let K := between H (u-B) (u+R+B)
  change R*q*(P.live L n s-P.live K n s) ≤ _
  have inactive (k : ℕ) (x : S) (hx : A x) (bad : K x ≤ 0) :
      R*q*(P.live L k x-P.live K k x) ≤ P.atTime (surplus H u) k x := by
    unfold K between at bad
    rcases min_le_iff.mp bad with low|high
    · have z := live_stop P L (s := x) low k
      apply le_trans _ (time_nonneg P (F := surplus H u) (fun _ => le_max_right _ _) k x)
      rw [z]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (live_nonneg _ _ _ _))
    · apply le_trans _ (stop k x hx (by linarith))
      exact mul_le_of_le_one_right (by positivity)
        ((sub_le_self _ (live_nonneg _ _ _ _)).trans (P.live_le _ _ _))
  induction n generalizing s with
  | zero =>
    by_cases hk : 0 < K s
    · have hl : 0 < L s := lt_of_lt_of_le hk (min_le_left _ _)
      simp only [Chain.live,if_pos hk,if_pos hl,sub_self,mul_zero]
      exact le_max_right _ _
    exact inactive 0 s hs (le_of_not_gt hk)
  | succ n ih =>
    by_cases hk : 0 < K s
    · have hl : 0 < L s := lt_of_lt_of_le hk (min_le_left _ _)
      simp only [Chain.live,if_pos hk,if_pos hl]
      rw [← Chain.step_sub, ← Chain.step_smul, Chain.time_succ]
      exact P.step_mono (fun i => ih _ (h.valid s hs i))
    exact inactive _ _ hs (le_of_not_gt hk)

end Sustained

end Passage
end FlagRecovery.Barrier
end

/-! ### PositiveBlock -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I] {p : Law I} {f : I → S → S}
    {H : S → ℝ} {A : S → Prop} {q B J : ℝ}

/-- Every upward displacement is accessible in bounded time with a common
    lower bound on the probability of a witnessing word. -/
def Rises (p : Law I) (f : I → S → S) (H : S → ℝ) (A : S → Prop) :=
  ∀ z : ℝ, ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
    ∀ s, A s → ∃ w : List I, w.length ≤ m ∧ δ ≤ p.weight w ∧
      H s + z ≤ H (Law.follow f w s)

theorem thin_strip (h : Sustained (p.run f) H A q B J)
    (up : Rises p f H A) (R : ℝ) :
    ∃ n : ℕ, ∀ u s, A s →
      (p.run f).live (between H (u-B) (u+R+B)) n s ≤ q/2 := by
  obtain ⟨m,δ,hd,hd',rise⟩ := up (R+2*B)
  have d : 0 ≤ 1-δ := sub_nonneg.mpr hd'
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos h.prob)
    (show 1-δ < 1 by linarith)
  refine ⟨k*m,fun u s hs => ?_⟩
  let F := between H (u-B) (u+R+B)
  have cap (x : S) (hx : A x) : (p.run f).live F m x ≤ 1-δ := by
    by_cases hF : 0 < F x
    · have low : 0 < H x - (u-B) := hF.trans_le (min_le_left _ _)
      obtain ⟨w,len,pr,gain⟩ := rise x hx
      have high : F (Law.follow f w x) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      exact (live_antitone _ F x len).trans
        ((miss_word p f F x w high).trans (sub_le_sub_left pr _))
    rw [live_stop _ F (le_of_not_gt hF)]
    exact d
  exact (live_geometric _ h.valid d F m cap k s hs).trans hk.le

theorem positive_block (h : Sustained (p.run f) H A q B J) (up : Rises p f H A) :
    ∃ n : ℕ, ∀ s, A s → H s + 1 ≤ (p.run f).atTime H n s := by
  have hp := h.prob
  have hb := h.buffer
  have hj := h.bound
  let C := (B+J)/q
  let R := (C+1)/(q*(q/2))
  have c : 0 ≤ C := by unfold C; positivity
  have hr : 0 < R := by unfold R; positivity
  have eq : R*q*(q/2) = C+1 := by unfold R; field_simp
  obtain ⟨n,win⟩ := thin_strip h up R
  refine ⟨n,fun s hs => ?_⟩
  let P := p.run f
  have l : C+1 ≤ P.atTime (surplus H (H s)) n s := by
    rw [← eq]
    have prob := sub_le_sub (h.stays s hs n) (win (H s) s hs)
    rw [show q-q/2 = q/2 by ring] at prob
    exact le_trans (mul_le_mul_of_nonneg_left prob (mul_pos hr hp).le)
      (h.upside (H s) hr n s hs)
  have r : P.atTime (deficit H (H s)) n s ≤ C := h.downside n hs
  have diff : (fun t => surplus H (H s) t - deficit H (H s) t) =
      fun t => H t - H s := by
    funext t
    unfold surplus deficit
    rcases le_total (H t) (H s) with lt|ge
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    rw [max_eq_left (by linarith),max_eq_right (by linarith),sub_zero]
  have qd := congrArg (fun F => P.atTime F n s) diff
  simp only [Chain.time_sub,Chain.time_const] at qd
  change H s + 1 ≤ P.atTime H n s
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### UnboundedProducts -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Irreducible

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V}

def UnboundedProducts (T : I → V →L[ℝ] V) : Prop :=
  ∀ L : ℝ, ∃ w, L < ‖prodOp T w‖

def boundedVectors (T : I → V →L[ℝ] V) : Submodule ℝ V where
  carrier := {x | ∃ L, ∀ w, ‖prodOp T w x‖ ≤ L}
  zero_mem' := ⟨0,fun w => by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun w => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (ha w) (hb w))⟩
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    exact ⟨‖c‖*a,fun w => by
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (ha w) (norm_nonneg _)⟩

variable [FiniteDimensional ℝ V]

theorem all_unbounded (hs : StrongAction T) (unb : UnboundedProducts T)
    {x : V} (hx : x ≠ 0) (L : ℝ) : ∃ w, L < ‖prodOp T w x‖ := by
  let U := boundedVectors T
  have proper : U ≠ ⊤ := by
    letI : CompleteSpace V := FiniteDimensional.complete ℝ V
    intro e
    obtain ⟨K,hK⟩ := banach_steinhaus (g := prodOp T)
      (fun y => (show y ∈ U by rw [e]; exact Submodule.mem_top))
    obtain ⟨w,hw⟩ := unb K
    exact hw.not_ge (hK w)
  by_contra! bound
  apply hx
  apply hs {U} (Set.finite_singleton _) (fun W h => by rw [show W = U from h]; exact proper)
    _ x ⟨U,rfl,L,bound⟩
  intro i
  rintro y ⟨W,hW,hw⟩
  have hy : y ∈ U := (show W = U from hW) ▸ hw
  obtain ⟨c,hc⟩ := hy
  exact ⟨U,rfl,c,fun v => hc (i :: v)⟩

variable [Fintype I]

theorem uniform_rise (p : Law I) (hs : StrongAction T)
    (inj : ∀ i, Function.Injective (T i)) (unb : UnboundedProducts T) :
    Rises p (fun i x => T i x) height (· ≠ 0) := by
  intro z
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let A := fun x : V => fun n : ℕ =>
    ∃ w : List I, w.length ≤ n ∧ 1 ≤ (n:ℝ)*p.weight w ∧
        Real.exp z < ‖prodOp T w x‖
  have mono (x) {n m : ℕ} (h : n ≤ m) (hn : A x n) : A x m := by
    obtain ⟨w,len,k,large⟩ := hn
    exact ⟨w,len.trans h,k.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h) (p.weight_pos _).le),large⟩
  have near (x : V) (hx : x ∈ Metric.sphere (0:V) 1) :
      ∃ k, ∀ᶠ y in 𝓝 x, A y k := by
    have hn : x ≠ 0 := norm_pos_iff.mp (by rw [show ‖x‖ = 1 by simpa using hx]; exact one_pos)
    obtain ⟨w,hw⟩ := all_unbounded hs unb hn (Real.exp z)
    obtain ⟨n,h⟩ := exists_nat_gt (max (w.length:ℝ) (1 / p.weight w))
    obtain ⟨len,pr⟩ := max_lt_iff.mp h
    refine ⟨n,?_⟩
    filter_upwards [((prodOp T w).continuous.norm.tendsto x).eventually
      (Ioi_mem_nhds hw)] with y hy
    exact ⟨w,by exact_mod_cast len.le,((div_lt_iff₀ (p.weight_pos _)).mp pr).le,hy⟩
  obtain ⟨k,hk⟩ := compact_index (isCompact_sphere (0:V) 1) A mono near
  have pos : 0 < ((k+1:ℕ):ℝ) := by positivity
  refine ⟨k+1,1/(k+1:ℕ),by positivity,
    (div_le_iff₀ pos).mpr (by simp),fun x hx => ?_⟩
  obtain ⟨w,len,pr,large⟩ := mono _ (Nat.le_succ k)
    (hk (‖x‖⁻¹ • x) (by simpa using normalize hx))
  refine ⟨w,len,(div_le_iff₀ pos).mpr (by rw [mul_comm]; exact pr),?_⟩
  have ne (v : List I) (y : V) (hy : y ≠ 0) : prodOp T v y ≠ 0 := by
    induction v generalizing y with
    | nil => exact hy
    | cons i v ih => exact ih _ (preserves inj y hy i)
  have e : z < height (prodOp T w (‖x‖⁻¹ • x)) := Real.lt_log_iff_exp_lt
    (lt_trans (Real.exp_pos _) large) |>.mpr large
  rw [scale_height hx (ne w x hx)] at e
  rw [app]
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### OperatorPassage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {p : Law I} {T : I → V →L[ℝ] V}

/-- A finite-horizon theorem on the *operator norm*. Strong irreducibility,
    unbounded products and a nonpositive top exponent suffice. No simple
    spectrum, equidistribution, variance or limit theorem is needed. -/
theorem first_passage (inj : ∀ i, Function.Injective (T i))
    (hs : StrongAction T) (unb : UnboundedProducts T) (slow : NoGrowth p T)
    {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    ∃ n, (opChain p T).live (fun B => ‖B‖ - l) n 1 < α := by
  by_contra! live
  obtain ⟨q,B,J,h⟩ := sustained hs inj hα hl live
  obtain ⟨b,gain⟩ := positive_block h (uniform_rise p hs inj unb)
  exact no_positive_block inj slow b gain

end Passage
end FlagRecovery.Barrier
end

/-! ### AffineRepresentation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight-normalized exterior action of an affine alphabet. -/
def weighted (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (i : I) :
    Form E r →L[ℝ] Form E r := (p.p i)⁻¹ • pull r (A i)

theorem weighted_inj (p : Law I) {A : I → E →L[ℝ] E}
    (onto : ∀ i, Function.Surjective (A i)) (r : ℕ) (i : I) :
    Function.Injective (weighted p A r i) := by
  intro f g h
  apply pull_injective r (onto i)
  exact smul_right_injective _ (inv_ne_zero (p.pos i).ne') h

theorem weighted_step (p : Law I) (A : I → E →L[ℝ] E) {r : ℕ}
    (i : I) {z : ℝ} {D : E →L[ℝ] E} {B : Form E r →L[ℝ] Form E r}
    (he : pull r D = z • B) :
    pull r (D*A i) = (z*p.p i) • (weighted p A r i * B) := by
  rw [pull_mul,he,weighted]
  apply ContinuousLinearMap.ext
  intro ω
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,mul_smul,smul_inv_smul₀ (p.pos i).ne']

theorem nontrivial_forms (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ)
    (unb : UnboundedProducts (weighted p A r)) : Nontrivial (Form E r) := by
  obtain ⟨w,hw⟩ := unb 0
  let Q := prodOp (weighted p A r) w
  by_contra! h
  have e : Q = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    exact Subsingleton.elim _ _
  exact (norm_pos_iff.mp hw) e

end Passage
end FlagRecovery.Barrier
end

/-! ### ProductExponent -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Topology Filter

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

/-- Expected logarithm of the full product norm. -/
def logmean (p : Law I) (T : I → V →L[ℝ] V) (n : ℕ) :=
  (opChain p T).atTime height n 1

omit [Fintype I] in
theorem next_injective (inj : ∀ i, Function.Injective (T i))
    (B : V →L[ℝ] V) (hb : Function.Injective B) (i : I) :
    Function.Injective (T i * B) := (inj i).comp hb

theorem op_on {F G : (V →L[ℝ] V) → ℝ}
    (inj : ∀ i, Function.Injective (T i)) (h : ∀ D : V →L[ℝ] V, Function.Injective D → F D ≤ G D)
    (n : ℕ) : (opChain p T).atTime F n 1 ≤ (opChain p T).atTime G n 1 :=
  time_on (opChain p T) (A := fun D : V →L[ℝ] V => Function.Injective D) (next_injective inj) h n
    (show Function.Injective (1 : V →L[ℝ] V) from Function.injective_id)

variable [Nontrivial V]

omit [Fintype I] in
theorem inj_nonzero {D : V →L[ℝ] V} (h : Function.Injective D) : D ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact fun e => hx (h (by rw [e]; rfl))

omit [Fintype I] in
theorem comp_log {C D : V →L[ℝ] V} (hc : Function.Injective C) (hd : Function.Injective D) :
    height (C*D) ≤ height C + height D := by
  have ne := inj_nonzero (D := C*D) (hc.comp hd)
  unfold height
  rw [← Real.log_mul (norm_ne_zero_iff.mpr (inj_nonzero hc))
    (norm_ne_zero_iff.mpr (inj_nonzero hd))]
  exact Real.log_le_log (norm_pos_iff.mpr ne) (norm_mul_le _ _)

theorem logmean_subadd (inj : ∀ i, Function.Injective (T i)) :
    Subadditive (logmean p T) := by
  intro m n
  have key (D : V →L[ℝ] V) (hd : Function.Injective D) :
      (opChain p T).atTime height n D ≤ height D + logmean p T n := by
    have e := op_on (p := p) (F := fun C => height (C*D))
      (G := fun C => height D + height C) inj
      (fun _ hc => (comp_log hc hd).trans_eq (add_comm _ _)) n
    simpa only [at_product,one_mul,Chain.time_add,Chain.time_const,logmean] using e
  have k := op_on (p := p) (F := (opChain p T).atTime height n)
    (G := fun D => height D + logmean p T n) inj key m
  simpa only [time_then,Chain.time_add,Chain.time_const,logmean] using k

theorem logmean_floor [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    BddBelow (Set.range fun n => logmean p T n / n) := by
  obtain ⟨J,hJ,jump⟩ := height_lower inj
  have low (n : ℕ) (x : V) (hx : x ≠ 0) :
      height x + n*(-J) ≤ (vectors p T).atTime height n x := by
    induction n generalizing x with
    | zero => simp [Chain.time_zero]
    | succ n ih =>
      rw [Chain.time_succ,Nat.cast_succ,← (vectors p T).step_const
        (height x + ((n:ℝ)+1)* -J) x]
      refine Chain.step_mono _ fun i => le_trans ?_ (ih (T i x) (preserves inj x hx i))
      linarith [jump x hx i]
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  refine ⟨-J,?_⟩
  rintro _ ⟨n,rfl⟩
  rcases n.eq_zero_or_pos with rfl|pos
  · simpa using hJ
  have h := (low n x hx).trans (log_dominates (p := p) inj n hx)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact le_of_add_le_add_left h

/-- No asymptotic theorem on random products is required to define this rate. -/
def exponent (p : Law I) (T : I → V →L[ℝ] V) :=
  sInf ((fun n : ℕ => logmean p T n / n) '' Set.Ici 1)

theorem rate_limit [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    Tendsto (fun n => logmean p T n / n) atTop (𝓝 (exponent p T)) := by
  have h := (logmean_subadd (p := p) inj).tendsto_lim (logmean_floor inj)
  rwa [Subadditive.lim] at h

end Passage
end FlagRecovery.Barrier
end

/-! ### LaplaceBlock -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {S I : Type*} [Fintype I] (P : Chain S I)

theorem laplace_derivative (H : S → ℝ) (n : ℕ) (x : S) :
    HasDerivAt (fun t => P.atTime (fun y => Real.exp (t*H y)) n x)
      (P.atTime H n x) 0 := by
  induction n generalizing x with
  | zero =>
    simpa only [Chain.time_zero,zero_mul,Real.exp_zero,one_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (H x)).exp
  | succ n ih =>
    exact HasDerivAt.fun_sum (u := univ)
      (A := fun i t => P.p x i * P.atTime (fun y => Real.exp (t*H y)) n (P.move x i))
      (A' := fun i => P.p x i * P.atTime H n (P.move x i))
      fun i _ => (ih (P.move x i)).const_mul (P.p x i)

theorem laplace_strict {H : S → ℝ} {n : ℕ} {x : S}
    (h : P.atTime H n x < 0) :
    ∃ t > 0, P.atTime (fun y => Real.exp (t*H y)) n x < 1 := by
  let f := fun t => P.atTime (fun y => Real.exp (t*H y)) n x
  have z : f 0 = 1 := by simp only [f,zero_mul,Real.exp_zero,Chain.time_const]
  have tend : Tendsto (fun t => t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] (0:ℝ)) (𝓝 (P.atTime H n x)) :=
    (laplace_derivative P H n x).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨t,ht,b⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (tend.eventually (gt_mem_nhds h))).exists
  rw [zero_add,z,smul_eq_mul] at b
  exact ⟨t,ht,sub_neg.mp (neg_of_mul_neg_right b (inv_pos.mpr ht).le)⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### NegativeBlock -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

/-- A small exponential moment at one time suffices for passage, even
    without any irreducibility. -/
theorem exponential_passage [Nontrivial V] (inj : ∀ i, Function.Injective (T i))
    {b : ℕ} (neg : logmean p T b < 0)
    {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    ∃ n, (opChain p T).live (fun B => ‖B‖ - l) n 1 < α := by
  let P := opChain p T
  obtain ⟨t,ht,strict⟩ := laplace_strict P (H := height) neg
  let F := fun D : V →L[ℝ] V => Real.exp (t*height D)
  let ρ := P.atTime F b 1
  have pos (D) : 0 ≤ F D := (Real.exp_pos _).le
  have pr : 0 ≤ ρ := time_nonneg P pos _ _
  have step (D : V →L[ℝ] V) (hd : Function.Injective D) :
      P.atTime F b D ≤ ρ * F D := by
    have le (C : V →L[ℝ] V) (hc : Function.Injective C) : F (C*D) ≤ F D * F C := by
      unfold F
      rw [← Real.exp_add,← mul_add,add_comm (height D)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (comp_log hc hd) ht.le)
    have e := op_on (p := p) (F := fun C => F (C*D)) (G := fun C => F D * F C) inj le b
    rw [at_product,one_mul,Chain.time_smul] at e
    exact e.trans_eq (mul_comm (F D) ρ)
  have many (k : ℕ) : P.atTime F (k*b) 1 ≤ ρ^k := by
    induction k with
    | zero =>
      simp [Chain.time_zero,F,height]
    | succ k ih =>
      have e := op_on (p := p) (F := P.atTime F b) (G := fun D => ρ * F D)
        inj step (k*b)
      change P.atTime (P.atTime F b) (k*b) 1 ≤ P.atTime (fun D => ρ * F D) (k*b) 1 at e
      rw [time_then,Chain.time_smul] at e
      rw [Nat.succ_mul,pow_succ']
      exact e.trans (mul_le_mul_of_nonneg_left ih pr)
  let c := Real.exp (t*Real.log l)
  have hc : 0 < c := Real.exp_pos _
  have tail := tendsto_pow_atTop_nhds_zero_of_lt_one pr strict
  obtain ⟨k,hk⟩ := (tail.eventually (gt_mem_nhds (mul_pos hc hα))).exists
  let H := fun D : V →L[ℝ] V => ‖D‖ - l
  have low (n : ℕ) (D) : c * P.live H n D ≤ P.atTime F n D := by
    induction n generalizing D with
    | zero =>
      simp only [Chain.live,Chain.time_zero]
      split
      · next h =>
        rw [mul_one]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Real.log_le_log hl (sub_pos.mp h).le) ht.le)
      · rw [mul_zero]
        exact pos D
    | succ n ih =>
      simp only [Chain.live,Chain.time_succ]
      split
      · rw [← Chain.step_smul]
        exact P.step_mono fun _ => ih _
      · rw [mul_zero]
        exact time_nonneg P pos (n+1) D
  exact ⟨k*b,lt_of_mul_lt_mul_left ((low _ _).trans_lt ((many k).trans_lt hk)) hc.le⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### EntropyRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) {T : I → V →L[ℝ] V}

/-- Shannon entropy in nats. -/
def Law.entropy := ∑ i, p.p i * (-Real.log (p.p i))

def rescale (T : I → V →L[ℝ] V) (i : I) : V →L[ℝ] V := (p.p i)⁻¹ • T i

theorem rescale_inj (inj : ∀ i, Function.Injective (T i)) (i : I) :
    Function.Injective (rescale p T i) :=
  fun _ _ h => inj i (smul_right_injective _ (inv_ne_zero (p.pos i).ne') h)

variable [Nontrivial V]

theorem scaled_mean (inj : ∀ i, Function.Injective (T i)) (n : ℕ)
    {D : V →L[ℝ] V} (hd : Function.Injective D) {c : ℝ} (hc : 0 < c) :
    (opChain p (rescale p T)).atTime height n (c • D) =
      (opChain p T).atTime height n D + Real.log c + (n:ℝ)*p.entropy := by
  induction n generalizing c D with
  | zero =>
    simp only [Chain.time_zero,height,norm_smul,Real.norm_eq_abs,abs_of_pos hc,
      Real.log_mul hc.ne' (norm_ne_zero_iff.mpr (inj_nonzero hd)),Nat.cast_zero,
      zero_mul]
    ring
  | succ n ih =>
    simp only [opChain,Law.take_out,Nat.cast_succ]
    let A := Real.log c + (n:ℝ)*p.entropy
    have e (i : I) :
        p.p i * (opChain p (rescale p T)).atTime height n (rescale p T i * (c • D)) =
        p.p i * (opChain p T).atTime height n (T i * D) +
          p.p i * A + p.p i * (-Real.log (p.p i)) := by
      have step : rescale p T i * (c • D) = ((p.p i)⁻¹ * c) • (T i * D) := by
        rw [rescale,smul_mul_assoc,mul_smul_comm,smul_smul]
      rw [step,ih (next_injective inj _ hd i) (mul_pos (inv_pos.mpr (p.pos _)) hc),
        Real.log_mul (inv_ne_zero (p.pos i).ne') hc.ne',Real.log_inv]
      unfold A
      ring
    refine Eq.trans (sum_congr rfl fun i _ => e i) ?_
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,p.total,one_mul]
    change (opChain p T).atTime height (n+1) D + A + p.entropy =
      (opChain p T).atTime height (n+1) D + Real.log c + ((n:ℝ)+1)*p.entropy
    unfold A
    ring

theorem logmean_rescale (inj : ∀ i, Function.Injective (T i)) (n : ℕ) :
    logmean p (rescale p T) n = logmean p T n + (n:ℝ)*p.entropy := by
  simpa only [one_smul,Real.log_one,add_zero] using scaled_mean p inj n
    (D := 1) (show Function.Injective (1 : V →L[ℝ] V) from Function.injective_id)
    one_pos

theorem rate_rescale [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    exponent p (rescale p T) = exponent p T + p.entropy := by
  refine tendsto_nhds_unique (rate_limit (rescale_inj p inj))
    (((rate_limit inj).add_const p.entropy).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [logmean_rescale p inj,add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem finite_test [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i))
    {a : ℝ} (h : exponent p T < a) :
    ∃ n : ℕ, 0 < n ∧ logmean p T n < (n:ℝ)*a := by
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((rate_limit inj).eventually (gt_mem_nhds h))).exists
  exact ⟨n,hn,((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp k).trans_eq (mul_comm _ _)⟩

end Passage
end FlagRecovery.Barrier
end
