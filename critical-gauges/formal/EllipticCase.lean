import OperatorGrowth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! ### QuadraticAction -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Real bilinear forms, evaluated on the diagonal when used as a height. -/
abbrev Quad (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

def shift (D : V →L[ℝ] V) : Quad V →ₗ[ℝ] Quad V where
  toFun Q := Q.bilinearComp D D
  map_add' Q R := by ext x y; rfl
  map_smul' a Q := by ext x y; rfl

theorem shift_apply (D : V →L[ℝ] V) (Q : Quad V) (x y : V) :
    shift D Q x y = Q (D x) (D y) := rfl

theorem shift_inj {D : V →L[ℝ] V} (onto : Function.Surjective D) :
    Function.Injective (shift D) := by
  intro Q R h
  ext u v
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

theorem quad_op (Q : Quad V) (x y : V) :
    ‖Q x y‖ ≤ ‖Q‖ * ‖x‖ * ‖y‖ :=
  ((Q x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (Q.le_opNorm x) (norm_nonneg _))

theorem quad_lower [FiniteDimensional ℝ V] :
    ∃ (Q : Quad V) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ Q x x := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let Q : Quad V := B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  let K := ‖e.symm.toContinuousLinearMap‖+1
  have pos : 0 < K := by unfold K; positivity
  refine ⟨Q,(K^2)⁻¹,by positivity,fun x => ?_⟩
  have first : ‖x‖ ≤ K*‖e x‖ := by
    have h := e.symm.toContinuousLinearMap.le_opNorm (e x)
    simpa only [ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] using
      h.trans (mul_le_mul_of_nonneg_right (show ‖e.symm.toContinuousLinearMap‖ ≤ K from
        le_add_of_nonneg_right one_pos.le) (norm_nonneg _))
  change (K^2)⁻¹ * ‖x‖^2 ≤ inner ℝ (e x) (e x)
  rw [real_inner_self_eq_norm_sq,inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) first _

end Passage
end FlagRecovery.Barrier
end

/-! ### SecondMoments -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) (T : I → V →L[ℝ] V)

/-- One step on second moments. -/
def update : Quad V →ₗ[ℝ] Quad V := ∑ i, p.p i • shift (T i)

theorem update_eval (Q : Quad V) (x y : V) :
    update p T Q x y = ∑ i, p.p i * Q (T i x) (T i y) := by
  simp only [update, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, shift_apply]

def level (Q : Quad V) : ℕ → Quad V
  | 0 => Q
  | n+1 => update p T (level Q n)

theorem level_eval (Q : Quad V) (x y : V) (n : ℕ) (B : V →L[ℝ] V) :
    level p T Q n (B x) (B y) =
      (opChain p T).atTime (fun D => Q (D x) (D y)) n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [level,update_eval,Chain.time_succ,Chain.step]
    exact sum_congr rfl fun i _ => congrArg (p.p i * ·) (ih (T i * B))

theorem level_bound (Q : Quad V) {K : ℝ} (bound : ∀ w, ‖prodOp T w‖ ≤ K)
    (n : ℕ) : ‖level p T Q n‖ ≤ ‖Q‖*K^2 := by
  let A := fun D => ∃ w, D = prodOp T w
  have ok (D) (h : A D) (i) : A ((opChain p T).move D i) := by
    obtain ⟨w,rfl⟩ := h
    exact ⟨w ++ [i],(snoc T w i).symm⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  let C := ‖Q‖*K^2*‖x‖*‖y‖
  let F := fun D : V →L[ℝ] V => Q (D x) (D y)
  have all (D) (h : A D) : -C ≤ F D ∧ F D ≤ C := by
    obtain ⟨w,rfl⟩ := h
    have lim (z : V) : ‖prodOp T w z‖ ≤ K*‖z‖ :=
      ((prodOp T w).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (bound w) (norm_nonneg _))
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    refine (quad_op Q _ _).trans ?_
    calc
      _ ≤ ‖Q‖*(K*‖x‖)*(K*‖y‖) := by
        have hK := (norm_nonneg _).trans (bound w)
        gcongr
        · exact lim x
        · exact lim y
      _ = C := by unfold C; ring
  have start : A 1 := ⟨[],rfl⟩
  have bottom := time_on _ ok (F := fun _ => -C) (G := F)
    (fun D h => (all D h).1) n start
  have top := time_on _ ok (F := F) (G := fun _ => C)
    (fun D h => (all D h).2) n start
  have e := level_eval p T Q x y n 1
  simp only [ContinuousLinearMap.one_apply] at e
  rw [Real.norm_eq_abs,e]
  rw [Chain.time_const] at top bottom
  exact abs_le.mpr ⟨bottom,top⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### FixedAverage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

/-- A bounded linear orbit has a fixed point satisfying all its common
    closed linear inequalities. -/
theorem fixed_average (L : V →ₗ[ℝ] V) (v : ℕ → V)
    (step : ∀ n, v (n+1) = L (v n)) {C : ℝ} (lim : ∀ n, ‖v n‖ ≤ C) :
    ∃ y, L y = y ∧ ∀ (g : V →ₗ[ℝ] ℝ) (a : ℝ), (∀ n, a ≤ g (v n)) → a ≤ g y := by
  let A := fun n : ℕ => ((n:ℝ)+1)⁻¹ • ∑ i ∈ range (n+1), v i
  have pos (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have bound (n : ℕ) : A n ∈ Metric.closedBall (0:V) C := by
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold A
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos _)),
      inv_mul_le_iff₀ (pos n)]
    refine (norm_sum_le _ _).trans ((sum_le_sum (s := range (n+1))
      (fun i _ => lim i)).trans_eq ?_)
    simp
  have error (n : ℕ) :
      ‖L (A n) - A n‖ ≤ 1 / ((n:ℝ)+1) * (C+C) := by
    unfold A
    rw [map_smul, map_sum, ← smul_sub, ← sum_sub_distrib]
    simp only [← step,sum_range_sub]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos _)),one_div]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (lim _) (lim _))) (inv_pos.mpr (pos n)).le
  have tend : Tendsto (fun n => L (A n) - A n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) error ?_)
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C+C)
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨y,_,φ,hφ,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  refine ⟨y,sub_eq_zero.mp (tendsto_nhds_unique
    (((L.continuous_of_finiteDimensional.tendsto y).comp conv).sub conv)
    (tend.comp hφ.tendsto_atTop)),?_⟩
  intro g a h
  apply ge_of_tendsto ((g.continuous_of_finiteDimensional.tendsto y).comp conv)
  refine Eventually.of_forall fun n => ?_
  change a ≤ g (A (φ n))
  unfold A
  rw [map_smul,smul_eq_mul,le_inv_mul_iff₀ (pos _),map_sum]
  refine le_trans ?_ (sum_le_sum (s := range (φ n+1)) (fun i _ => h i))
  simp

end Passage
end FlagRecovery.Barrier
end

/-! ### HarmonicForm -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

theorem persistence_lower {Q : Quad V} {c r : ℝ} (hc : 0 < c)
    (lo : ∀ x, c*‖x‖^2 ≤ Q x x) (hr : 0 < r)
    (n : ℕ) (x : V) : c*r^2*lasts p T x r n ≤ level p T Q n x x := by
  have nn (j : ℕ) (y : V) : 0 ≤ level p T Q j y y := by
    induction j generalizing y with
    | zero => exact le_trans (by positivity) (lo y)
    | succ j ih =>
      rw [level,update_eval]
      exact sum_nonneg fun i _ => mul_nonneg (p.pos i).le (ih _)
  induction n generalizing x with
  | zero =>
    simp only [lasts,Chain.live]
    split
    · next h =>
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
        (sub_pos.mp h).le 2) hc.le).trans (lo _)
    · rw [mul_zero]
      exact nn _ _
  | succ n ih =>
    by_cases h : 0 < ‖x‖-r
    · simp only [lasts,Chain.live,if_pos h,level,update_eval,← Chain.step_smul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (T i x)) (p.pos i).le
    · simp only [lasts,Chain.live,if_neg h,mul_zero]
      exact nn _ _

/-- Persistence and uniform boundedness give a coercive harmonic form. -/
theorem harmonic_form [FiniteDimensional ℝ V] {K : ℝ}
    (bound : ∀ w, ‖prodOp T w‖ ≤ K) {r : ℝ} (hr : 0 < r)
    (last : ∀ x : V, ‖x‖ = 1 → ∀ n, r ≤ lasts p T x r n) :
    ∃ (B : Quad V) (a : ℝ), 0 < a ∧ (∀ x, a*‖x‖^2 ≤ B x x) ∧ update p T B = B := by
  obtain ⟨Q,c,hc,lo⟩ := quad_lower (V := V)
  obtain ⟨B,fix,pass⟩ := fixed_average (update p T) (level p T Q)
    (fun _ => rfl) (level_bound p T Q bound)
  let a := c*r^2*r
  have unit (x : V) (hx : ‖x‖ = 1) : a ≤ B x x := by
    let g := (ContinuousLinearMap.apply ℝ ℝ x).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) x)
    exact pass g.toLinearMap a fun n =>
      (mul_le_mul_of_nonneg_left (last x hx n) (show 0 ≤ c*r^2 by positivity)).trans
        (persistence_lower hc lo hr n x)
  refine ⟨B,a,by unfold a; positivity,?_,fix⟩
  intro x
  by_cases h : x = 0
  · simp [h]
  have H := unit _ (normalize h)
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at H
  have pos := norm_pos_iff.mpr h
  field_simp at H
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### InverseBounds -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Irreducible

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V}

/-- Uniform bounds on all products and their inverses. -/
def TwoSided (T : I → V →L[ℝ] V) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ w x,
    ‖prodOp T w x‖ ≤ K*‖x‖ ∧ ‖x‖ ≤ K*‖prodOp T w x‖

theorem nontrivial_of_not_twoSided (h : ¬TwoSided T) : Nontrivial V := by
  by_contra! sub
  refine h ⟨1,one_pos,fun w x => ?_⟩
  rw [show prodOp T w x = x by exact Subsingleton.elim _ _,one_mul]
  exact ⟨le_rfl,le_rfl⟩

variable [FiniteDimensional ℝ V]

theorem invert (inj : ∀ i, Function.Injective (T i)) :
    ∃ S : I → V →L[ℝ] V, (∀ i y, T i (S i y) = y) ∧
      ∀ w x, prodOp S w.reverse (prodOp T w x) = x := by
  have bij (i : I) : Function.Bijective (T i).toLinearMap :=
    ⟨inj i,LinearMap.surjective_of_injective (K := ℝ) (V := V)
      (f := (T i).toLinearMap) (inj i)⟩
  let e (i) := (LinearEquiv.ofBijective (T i).toLinearMap (bij i)).toContinuousLinearEquiv
  let S := fun i => (e i).symm.toContinuousLinearMap
  refine ⟨S,fun i y => (e i).apply_symm_apply y,?_⟩
  intro w
  induction w with
  | nil => exact fun _ => rfl
  | cons i w ih =>
    intro x
    rw [List.reverse_cons,snoc,ContinuousLinearMap.mul_apply,prodOp,
      ContinuousLinearMap.mul_apply,ih]
    exact (e i).symm_apply_apply _

/-- A nonzero bounded set preserved in both directions forces all products
    to be uniformly bounded below as well as above. -/
theorem twoSided_of_set (inj : ∀ i, Function.Injective (T i)) (hs : StrongAction T)
    {K : ℝ} (bound : ∀ w, ‖prodOp T w‖ ≤ K)
    {X : Set V} (stable : ∀ i x, T i x ∈ X ↔ x ∈ X)
    {L : ℝ} (size : ∀ x ∈ X, ‖x‖ ≤ L) {y : V} (hy : y ∈ X) (ne : y ≠ 0) :
    TwoSided T := by
  obtain ⟨S,back,undo⟩ := invert inj
  have inside (x) (hx : x ∈ X) : x ∈ boundedVectors S := by
    refine ⟨L,fun w => size _ ?_⟩
    induction w generalizing x with
    | nil => exact hx
    | cons i v ih => exact ih (S i x) ((stable i (S i x)).mp (by rw [back]; exact hx))
  have top : boundedVectors S = ⊤ := by
    by_contra h
    exact hs.escape (X := X) (fun i _ hx => (stable i _).mpr hx) hy ne
      (Set.finite_singleton (boundedVectors S))
      (fun U hu => by rw [show U = boundedVectors S from hu]; exact h)
      (fun x hx => ⟨_,rfl,inside _ hx⟩)
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨J,hJ⟩ := banach_steinhaus (g := prodOp S)
    (fun x => (show x ∈ boundedVectors S by rw [top]; exact Submodule.mem_top))
  let C := max 1 (max K J)
  refine ⟨C,lt_of_lt_of_le one_pos (le_max_left _ _),fun w x => ⟨?_,?_⟩⟩
  · exact ((prodOp T w).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((bound w).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg _))
  · have e := (prodOp S w.reverse).le_opNorm (prodOp T w x)
    rw [undo] at e
    exact e.trans (mul_le_mul_of_nonneg_right
      ((hJ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))

end Passage
end FlagRecovery.Barrier
end

/-! ### BoundedPersistence -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} (p : Law I)

theorem no_exit {S : Type*} (P : Chain S I) {A : S → Prop}
    (ok : ∀ x, A x → ∀ i, A (P.move x i)) {F : S → ℝ} (pos : ∀ x, A x → 0 < F x)
    (n : ℕ) {x : S} (hx : A x) : P.live F n x = 1 := by
  induction n generalizing x with
  | zero => exact if_pos (pos _ hx)
  | succ n ih =>
    simp only [Chain.live,if_pos (pos _ hx),Chain.step]
    refine Eq.trans ?_ (P.total x)
    exact sum_congr rfl fun i _ => by rw [ih (ok _ hx i),mul_one]

theorem TwoSided.persists (h : TwoSided T) :
    ∃ r > 0, ∀ x : V, ‖x‖ = 1 → ∀ n, r ≤ lasts p T x r n := by
  obtain ⟨K,hK,k⟩ := h
  let r := min 1 (1/(K+1))
  refine ⟨r,by unfold r; positivity,fun x hx n => ?_⟩
  have m (w) : r < ‖prodOp T w x‖ := by
    refine (min_le_right _ _).trans_lt ?_
    have b := (k w x).2
    rw [hx] at b
    exact lt_of_lt_of_le (one_div_lt_one_div_of_lt hK (lt_add_one K))
      ((div_le_iff₀ hK).mpr (by rw [mul_comm]; exact b))
  let A := fun y => ∃ w, y = prodOp T w x
  have ok (y) (hy : A y) (i) : A ((vectors p T).move y i) := by
    obtain ⟨w,rfl⟩ := hy
    exact ⟨w ++ [i],by rw [snoc]; rfl⟩
  have pos (y) (hy : A y) : 0 < ‖y‖ - r := by
    obtain ⟨w,rfl⟩ := hy
    exact sub_pos.mpr (m w)
  exact (min_le_left _ _).trans_eq
    (no_exit (vectors p T) ok (F := fun y => ‖y‖ - r) pos n (x := x) ⟨[],rfl⟩).symm

variable [FiniteDimensional ℝ V]

theorem TwoSided.harmonic (h : TwoSided T) :
    ∃ (B : Quad V) (a : ℝ), 0 < a ∧ (∀ x, a*‖x‖^2 ≤ B x x) ∧ update p T B = B := by
  obtain ⟨r,hr,hp⟩ := h.persists p
  obtain ⟨K,hK,k⟩ := h
  exact harmonic_form (K := K)
    (fun w => (prodOp T w).opNorm_le_bound hK.le fun x => (k w x).1) hr hp

end Passage
end FlagRecovery.Barrier
end

/-! ### MaximumOrbit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

theorem at_maximum {Q : Quad V} (fix : update p T Q = Q)
    {x : V} (best : ∀ i, Q (T i x) (T i x) ≤ Q x x) (i : I) :
    Q (T i x) (T i x) = Q x x := by
  have e : ∑ j, p.p j * (Q x x - Q (T j x) (T j x)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,← update_eval,fix,sub_self]
  have nn (j) : 0 ≤ p.p j * (Q x x - Q (T j x) (T j x)) :=
    mul_nonneg (p.pos _).le (sub_nonneg.mpr (best _))
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp e i (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (p.pos _).ne')).symm

/-- On the compact closure of a nonzero orbit, every point of maximum
    energy generates an entire orbit at that same positive energy. -/
theorem peak_on [FiniteDimensional ℝ V]
    {K : ℝ} (bound : ∀ w, ‖prodOp T w‖ ≤ K) {Q : Quad V}
    (fix : update p T Q = Q) (z : V) :
    ∃ y ∈ closure (Set.range fun w => prodOp T w z),
      Q z z ≤ Q y y ∧ ∀ w, Q (prodOp T w y) (prodOp T w y) = Q y y := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let X := Set.range fun w => prodOp T w z
  have mem : z ∈ closure X := subset_closure ⟨[],rfl⟩
  have inside : X ⊆ Metric.closedBall (0:V) (K*‖z‖) := by
    rintro _ ⟨w,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((prodOp T w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bound w) (norm_nonneg _))
  have compact := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure (closure_minimal inside Metric.isClosed_closedBall)
  have inv (i : I) : Set.MapsTo (T i) (closure X) (closure X) := by
    refine Set.MapsTo.closure ?_ (T i).continuous
    rintro _ ⟨w,rfl⟩
    exact ⟨w ++ [i],by simp only [snoc]; rfl⟩
  let F := fun x => Q x x
  have cont : Continuous F := by unfold F; fun_prop
  obtain ⟨y,hy,maxi⟩ := compact.exists_isMaxOn ⟨z,mem⟩ cont.continuousOn
  refine ⟨y,hy,maxi mem,?_⟩
  suffices h : ∀ (w : List I) (x : V), x ∈ closure X → F x = F y →
      F (prodOp T w x) = F y from fun w => h w y hy rfl
  intro w
  induction w with
  | nil => exact fun _ _ eq => eq
  | cons i w ih =>
    intro x hx eq
    have step : F (T i x) = F x :=
      at_maximum fix (x := x) (fun j => (maxi (inv j hx)).trans_eq eq.symm) i
    exact ih _ (inv i hx) (step.trans eq)

end Passage
end FlagRecovery.Barrier
end

/-! ### QuadraticEquations -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All quadratic equations, with a constant term, valid on X. -/
def equations (X : Set V) : Submodule ℝ (Quad V × ℝ) where
  carrier := {z | ∀ x ∈ X, z.1 x x = z.2}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb x hx
    exact congrArg₂ (· + ·) (ha x hx) (hb x hx)
  smul_mem' := by
    intro c a ha x hx
    exact congrArg (c * ·) (ha x hx)

theorem onto_invariant {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {L : U →ₗ[ℝ] U} {S : Submodule ℝ U}
    (inj : Function.Injective L) (ok : ∀ x ∈ S, L x ∈ S) {z : U} (hz : z ∈ S) :
    ∃ u ∈ S, L u = z := by
  let F : S →ₗ[ℝ] S := L.restrict ok
  have small : Function.Injective F := by
    intro a b h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  have onto : Function.Surjective F :=
    LinearMap.surjective_of_injective (K := ℝ) (V := S) (f := F) small
  obtain ⟨u,hu⟩ := onto ⟨z,hz⟩
  exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

variable [FiniteDimensional ℝ V]

/-- If an invertible linear transformation preserves X forwards, all its
    quadratic equations pull back under the inverse too. -/
theorem equations_backwards {X : Set V} {D : V →L[ℝ] V}
    (onto : Function.Surjective D) (stable : Set.MapsTo D X X)
    {y : V} (hy : D y ∈ X) {z : Quad V × ℝ} (hz : z ∈ equations X) :
    z.1 y y = z.2 := by
  let L := (shift D).prodMap (LinearMap.id (R := ℝ) (M := ℝ))
  have inj : Function.Injective L := by
    intro a b h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    exact Prod.ext (shift_inj onto e₁) e₂
  have ok : ∀ u ∈ equations X, L u ∈ equations X :=
    fun _ hu x hx => hu _ (stable hx)
  obtain ⟨u,hu,eq⟩ := onto_invariant (U := Quad V × ℝ)
    (L := L) (S := equations X) inj ok hz
  rw [← eq]
  exact hu _ hy

end Passage
end FlagRecovery.Barrier
end

/-! ### NoncompactPassage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

def shell (T : I → V →L[ℝ] V) (Q : Quad V) (c : ℝ) :=
  {x | ∀ w, Q (prodOp T w x) (prodOp T w x) = c}

/-- Saturating by all equations of constant energy gives invariance
    under the inverses as well. -/
theorem shell_invariant (inj : ∀ i, Function.Injective (T i))
    (Q : Quad V) (c : ℝ) (i : I) (x : V) :
    T i x ∈ shell T Q c ↔ x ∈ shell T Q c := by
  let X := shell T Q c
  have fwd (i) : Set.MapsTo (T i) X X :=
    fun _ hx w => hx (i :: w)
  refine ⟨fun hx w => ?_,fun hx => fwd i hx⟩
  have onto : Function.Surjective (T i) :=
    LinearMap.surjective_of_injective (K := ℝ) (V := V)
      (f := (T i).toLinearMap) (inj i)
  have mem : (shift (prodOp T w) Q,c) ∈ equations X := fun _ hu => hu w
  exact equations_backwards onto (fwd i) hx mem

theorem rigidity (inj : ∀ i, Function.Injective (T i)) (hs : StrongAction T)
    {K : ℝ} (bound : ∀ w, ‖prodOp T w‖ ≤ K)
    {Q : Quad V} {a : ℝ} (ha : 0 < a) (lo : ∀ x, a*‖x‖^2 ≤ Q x x)
    {y : V} {c : ℝ} (hc : 0 < c)
    (orb : ∀ w, Q (prodOp T w y) (prodOp T w y) = c) : TwoSided T := by
  let X := shell T Q c
  have size (x) (hx : x ∈ X) : ‖x‖ ≤ Real.sqrt (c/a) := by
    apply Real.le_sqrt_of_sq_le
    refine (le_div_iff₀ ha).mpr ?_
    rw [mul_comm]
    exact (lo _).trans_eq (hx [])
  have ne : y ≠ 0 := by
    have h : Q y y = c := orb []
    rintro rfl
    simp at h
    exact hc.ne h
  exact twoSided_of_set inj hs bound (shell_invariant inj Q c) size orb ne

variable [Fintype I] {p : Law I}

/-- Only two-sided boundedness can obstruct passage at nonpositive
    exponential rate. This includes the bounded non-group case. -/
theorem noncompact_passage (inj : ∀ i, Function.Injective (T i))
    (hs : StrongAction T) (nc : ¬ TwoSided T) (slow : NoGrowth p T)
    {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    ∃ n, (opChain p T).live (fun B => ‖B‖ - l) n 1 < α := by
  letI := nontrivial_of_not_twoSided nc
  by_cases h : UnboundedProducts T
  · exact first_passage inj hs h slow hl hα
  unfold UnboundedProducts at h
  push Not at h
  obtain ⟨K,bound⟩ := h
  by_contra! live
  obtain ⟨r,hr,last⟩ := all_directions hs inj hα hl live
  obtain ⟨Q,a,ha,lo,fix⟩ := harmonic_form bound hr last
  obtain ⟨z,hz⟩ := exists_ne (0:V)
  obtain ⟨y,_,hy,orb⟩ := peak_on bound fix z
  have pos : 0 < Q z z := lt_of_lt_of_le (by have := norm_pos_iff.mpr hz; positivity) (lo z)
  have hc : 0 < Q y y := pos.trans_le hy
  exact nc (rigidity inj hs bound ha lo hc orb)

end Passage
end FlagRecovery.Barrier
end

/-! ### UniformIsometry -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

theorem pull_into_shell (inj : ∀ i, Function.Injective (T i))
    {Q : Quad V} {c : ℝ} {y : V} (hy : y ∈ shell T Q c) (w : List I) :
    ∃ u ∈ shell T Q c, prodOp T w u = y := by
  induction w with
  | nil => exact ⟨y,hy,rfl⟩
  | cons i w ih =>
    obtain ⟨v,hv,eq⟩ := ih
    obtain ⟨u,e⟩ := LinearMap.surjective_of_injective (K := ℝ) (V := V)
      (f := (T i).toLinearMap) (inj i) v
    change T i u = v at e
    refine ⟨u,(shell_invariant inj Q c i u).mp (by rw [e]; exact hv),?_⟩
    change prodOp T w (T i u) = y
    rw [e,eq]

omit [FiniteDimensional ℝ V] in
theorem shell_closed (T : I → V →L[ℝ] V) (Q : Quad V) (c : ℝ) :
    IsClosed (shell T Q c) := by
  simp only [shell,Set.setOf_forall]
  apply isClosed_iInter
  intro w
  exact isClosed_eq (by fun_prop) continuous_const

/-- A maximum on the orbit closure can be pulled back arbitrarily near
    the initial vector. This avoids compact-group integration. -/
theorem TwoSided.isometry [Fintype I] (h : TwoSided T)
    (inj : ∀ i, Function.Injective (T i)) {p : Law I} {Q : Quad V}
    (fix : update p T Q = Q) (i : I) (x : V) : Q (T i x) (T i x) = Q x x := by
  obtain ⟨K,hK,k⟩ := h
  have bound (w) := (prodOp T w).opNorm_le_bound hK.le fun z => (k w z).1
  obtain ⟨y,hy,_,orb⟩ := peak_on bound fix x
  have hx : x ∈ shell T Q (Q y y) := by
    rw [← (shell_closed T Q (Q y y)).closure_eq,Metric.mem_closure_iff]
    intro ε he
    obtain ⟨_,⟨w,rfl⟩,near⟩ := Metric.mem_closure_iff.mp hy (ε/K) (div_pos he hK)
    obtain ⟨u,hu,eq⟩ := pull_into_shell inj orb w
    refine ⟨u,hu,?_⟩
    rw [dist_eq_norm]
    apply ((k w (x-u)).2).trans_lt
    rw [map_sub,eq,← dist_eq_norm,dist_comm,mul_comm]
    exact (lt_div_iff₀ hK).mp near
  exact (show Q (T i x) (T i x) = Q y y from hx [i]).trans
    (show Q x x = Q y y from hx []).symm

end Passage
end FlagRecovery.Barrier
end

/-! ### EllipticException -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V}

/-- Each generator is an isometry for a single positive quadratic form.
    Only the diagonal is relevant, so a bilinear representative need not
    itself be symmetric. -/
def Elliptic (T : I → V →L[ℝ] V) : Prop :=
  ∃ (B : Quad V) (a : ℝ), 0 < a ∧ (∀ x, a*‖x‖^2 ≤ B x x) ∧
    ∀ i x, B (T i x) (T i x) = B x x

theorem Elliptic.twoSided (h : Elliptic T) : TwoSided T := by
  obtain ⟨B,a,ha,lo,inv⟩ := h
  have same (w : List I) (x : V) : B (prodOp T w x) (prodOp T w x) = B x x := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih => exact (ih (T i x)).trans (inv i x)
  let K := Real.sqrt (‖B‖/a+1)
  have pos : 0 < K := by unfold K; positivity
  have k (x y : V) (h : B x x = B y y) : ‖x‖ ≤ K*‖y‖ := by
    have high : B y y ≤ ‖B‖*‖y‖^2 := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
      exact quad_op _ _ _
    have e := (lo x).trans (h.le.trans high)
    have eq : K^2 = ‖B‖/a+1 := Real.sq_sqrt (by positivity)
    have b : ‖x‖^2 ≤ (K*‖y‖)^2 := by
      rw [mul_pow,eq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (show (0:ℝ) ≤ 1 by norm_num)) (sq_nonneg _))
      rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
      exact e
    nlinarith [norm_nonneg x, mul_nonneg pos.le (norm_nonneg y)]
  exact ⟨K,pos,fun w x => ⟨k _ _ (same w x),k _ _ (same w x).symm⟩⟩

theorem twoSided_iff [Fintype I] [FiniteDimensional ℝ V]
    (p : Law I) (inj : ∀ i, Function.Injective (T i)) :
    TwoSided T ↔ Elliptic T := by
  refine ⟨fun h => ?_,Elliptic.twoSided⟩
  obtain ⟨B,a,ha,lo,fix⟩ := h.harmonic p
  exact ⟨B,a,ha,lo,h.isometry inj fix⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### EntropyPassage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V}

/-- Hypotheses at and below the entropy threshold for the unscaled action.
    The two algebraic conditions are only required at equality. -/
def BelowOrCritical (p : Law I) (T : I → V →L[ℝ] V) : Prop :=
  exponent p T + p.entropy < 0 ∨
    (exponent p T + p.entropy = 0 ∧ StrongAction T ∧ ¬Elliptic (rescale p T))

theorem strong_rescale (p : Law I) (hs : StrongAction T) :
    StrongAction (rescale p T) := by
  intro F fin pr stable
  refine hs F fin pr ?_
  intro i x hx
  obtain ⟨W,hW,hw⟩ := stable i hx
  have h : (p.p i)⁻¹ • T i x ∈ W := hw
  exact ⟨W,hW,by simpa only [smul_inv_smul₀ (p.pos i).ne'] using W.smul_mem (p.p i) h⟩

variable [FiniteDimensional ℝ V]

theorem entropy_passage (inj : ∀ i, Function.Injective (T i))
    (h : BelowOrCritical p T) {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    ∃ n, (opChain p (rescale p T)).live (fun B => ‖B‖ - l) n 1 < α := by
  rcases subsingleton_or_nontrivial V with sub|nt
  · have z : (1 : V →L[ℝ] V) = 0 := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    exact ⟨0,by simp [Chain.live,z,hl.not_gt,hα]⟩
  have hi := rescale_inj p inj
  have e := rate_rescale p inj
  rcases h with low|⟨eq,hs,ne⟩
  · obtain ⟨n,_,neg⟩ := finite_test p hi (e.trans_lt low)
    rw [mul_zero] at neg
    exact exponential_passage hi neg hl hα
  · refine noncompact_passage hi (strong_rescale p hs)
      ((twoSided_iff p hi).not.mpr ne) ?_ hl hα
    intro ε he
    exact finite_test p hi ((e.trans eq).trans_lt he)

omit [FiniteDimensional ℝ V] in
theorem elliptic_obstruction [Nontrivial V] (p : Law I)
    (h : Elliptic T) : ∃ l > 0, ∀ n, (opChain p T).live (fun B => ‖B‖ - l) n 1 = 1 := by
  obtain ⟨K,hK,k⟩ := h.twoSided
  let l := 1/(K+1)
  let A := fun D => ∃ w, D = prodOp T w
  have ok (D) (h : A D) (i) : A ((opChain p T).move D i) := by
    obtain ⟨w,rfl⟩ := h
    exact ⟨w ++ [i],(snoc T w i).symm⟩
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  let u := ‖x‖⁻¹ • x
  have norm : ‖u‖ = 1 := normalize hx
  have pos (D) (hd : A D) : 0 < ‖D‖-l := by
    obtain ⟨w,rfl⟩ := hd
    have b := (k w u).2.trans
      (mul_le_mul_of_nonneg_left ((prodOp T w).le_opNorm u) hK.le)
    rw [norm,mul_one] at b
    exact sub_pos.mpr (lt_of_lt_of_le (one_div_lt_one_div_of_lt hK (lt_add_one K))
      ((div_le_iff₀ hK).mpr (by rw [mul_comm]; exact b)))
  exact ⟨l,by unfold l; positivity,fun n =>
    no_exit (opChain p T) ok (F := fun D => ‖D‖ - l) pos n ⟨[],rfl⟩⟩

end Passage
end FlagRecovery.Barrier
end
