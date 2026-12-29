import ExteriorCosts
import FirstHits
import Mathlib.Analysis.InnerProductSpace.SingularValues
import WordExcursions
import RealDimension
import ObservationModuli

/-! ### StretchForm -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

theorem weighted_switch (ω : Form E r) (x : E) (v : Fin r → E)
    (c : Fin r → ℝ) (s : Finset (Fin r)) :
    ω (s.piecewise (fun i => c i • x) v) =
      (∏ i ∈ s, c i) * ω (s.piecewise (fun _ => x) v) := by
  let m := s.piecewise (fun _ => x) v
  have eq : s.piecewise (fun i => c i • x) v =
      s.piecewise (fun i => c i • m i) m := by
    funext i
    by_cases hi : i ∈ s <;> simp [m,hi]
  rw [eq,ω.map_piecewise_smul,smul_eq_mul]

/-- Pullback varies affinely under a rank-one perturbation. -/
theorem switch_affine (ω : Form E r) (x : E) (v : Fin r → E) (c : Fin r → ℝ)
    (a : ℝ) :
    let value := fun t : ℝ => ω ((fun i => ((t-1)*c i) • x) + v)
    value a = (1+a)/2 * value 1 + (1-a)/2 * value (-1) := by
  dsimp only
  simp only [map_add_univ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [weighted_switch]
  rcases lt_or_ge 1 s.card with big|small
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp big
    have z := ω.map_eq_zero_of_eq (s.piecewise (fun _ => x) v)
      (i := i) (j := j) (by simp [hi,hj]) ne
    simp [z]
  · rcases lt_or_eq_of_le small with l|e
    · have a0 : s = ∅ := card_eq_zero.mp (by omega)
      rw [a0]; simp only [prod_empty]; ring
    obtain ⟨i,rfl⟩ := card_eq_one.mp e
    simp only [prod_singleton]
    ring

def stretch (f : E →L[ℝ] ℝ) (x : E) (a : ℝ) : E →L[ℝ] E :=
  (a-1) • f.smulRight x + 1

theorem stretch_value (f : E →L[ℝ] ℝ) (x : E) (a : ℝ) (y : E) :
    stretch f x a y = ((a-1)*f y) • x + y := by
  simp [stretch,smul_smul]

theorem stretch_pull (r : ℕ) (f : E →L[ℝ] ℝ) (x : E) (a : ℝ) :
    pull r (stretch f x a) = ((1+a)/2) • pull r (stretch f x 1) +
      ((1-a)/2) • pull r (stretch f x (-1)) := by
  ext ω v
  have e (t : ℝ) : stretch f x t ∘ v = (fun i => ((t-1)*(f ∘ v) i) • x) + v :=
    funext fun i => stretch_value f x t (v i)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,pull_apply,e]
  exact switch_affine ω x v (f ∘ v) a

theorem pull_norm_bound (r : ℕ) {D : E →L[ℝ] E} {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ x, ‖D x‖ ≤ b * ‖x‖) : ‖pull r D‖ ≤ b ^ r := by
  have le := D.opNorm_le_bound hb bound
  refine (pull r D).opNorm_le_bound (pow_nonneg hb _) fun ω => ?_
  apply (ω.norm_compContinuousLinearMap_le D).trans
  rw [Fintype.card_fin,mul_comm (b^r)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg D) le r) (norm_nonneg ω)

theorem pull_contraction (r : ℕ) {D : E →L[ℝ] E} (bound : ∀ x, ‖D x‖ ≤ ‖x‖) :
    ‖pull r D‖ ≤ 1 := by
  simpa using pull_norm_bound r zero_le_one (D := D) (fun x => by simpa using bound x)

theorem stretch_bound (r : ℕ) {f : E →L[ℝ] ℝ} {x : E}
    (reflected : ∀ y, ‖stretch f x (-1) y‖ ≤ ‖y‖) {a : ℝ} (ha : 1 ≤ a) :
    ‖pull r (stretch f x a)‖ ≤ a := by
  have u := pull_contraction r reflected
  have v := pull_contraction r (D := stretch f x 1)
    (fun y => by simp [stretch_value])
  rw [stretch_pull]
  apply (norm_add_le (((1+a)/2) • pull r (stretch f x 1))
    (((1-a)/2) • pull r (stretch f x (-1)))).trans
  have scal {U : Type _} [NormedAddCommGroup U] [NormedSpace ℝ U]
      (z : ℝ) (B : U →L[ℝ] U) : ‖z • B‖ = |z| * ‖B‖ := by rw [norm_smul,Real.norm_eq_abs]
  rw [scal _ (pull r (stretch f x 1)),scal _ (pull r (stretch f x (-1))),
    abs_of_nonneg (by linarith : 0 ≤ (1+a)/2),
    abs_of_nonpos (by linarith : (1-a)/2 ≤ 0)]
  linarith [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ -((1-a)/2)),
    mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ (1+a)/2)]

end Passage
end FlagRecovery.Barrier
end

/-! ### VolumeEvaluation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

variable [FiniteDimensional ℝ E] {D A : E →L[ℝ] E}

theorem evaluation_bound {J : Type*} (b : Basis J ℝ E) (s : Fin r → J)
    (hs : Function.Injective s) (c : Fin r → ℝ)
    (diag : ∀ i : Fin r, D (b (s i)) = c i • b (s i)) :
    ∏ i, c i ≤ ‖pull r D‖ := by
  let F := ContinuousAlternatingMap.apply ℝ E ℝ (b ∘ s)
  have nz : F ≠ 0 := by
    obtain ⟨ω,hω⟩ := coordinate_volume b _ hs
    intro h
    change F ω = 1 at hω
    rw [h] at hω
    exact zero_ne_one hω
  have e : F.comp (pull r D) = (∏ i, c i) • F := by
    apply ContinuousLinearMap.ext
    intro ω
    change ω (D ∘ (b ∘ s)) = (∏ i, c i) • ω (b ∘ s)
    have k : D ∘ (b ∘ s) = (fun i => c i • (b ∘ s) i) := funext diag
    rw [k,ω.map_smul_univ]
  have le := F.opNorm_comp_le (pull r D)
  have scal {U : Type _} [NormedAddCommGroup U] [NormedSpace ℝ U]
      (z : ℝ) (B : U →L[ℝ] ℝ) : ‖z • B‖ = |z| * ‖B‖ := by rw [norm_smul,Real.norm_eq_abs]
  rw [e,scal _ F,mul_comm] at le
  exact (le_abs_self _).trans (le_of_mul_le_mul_left le (norm_pos_iff.mpr nz))

theorem pull_compare (r : ℕ) (hd : Function.Injective D)
    (h : ∀ x, ‖A x‖ ≤ ‖D x‖) : ‖pull r A‖ ≤ ‖pull r D‖ := by
  let B := LinearEquiv.ofBijective D.toLinearMap
    ⟨hd,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hd⟩
  let S := A * B.symm.toLinearMap.toContinuousLinearMap
  have eq (x : E) : S (D x) = A x := by
    change A (B.symm (B x)) = _
    rw [B.symm_apply_apply]
  have fact : A = S * D := ContinuousLinearMap.ext fun x => (eq x).symm
  have c : ‖pull r S‖ ≤ 1 := by
    apply pull_contraction
    intro y
    obtain ⟨x,rfl⟩ := B.surjective y
    change ‖S (D x)‖ ≤ ‖D x‖
    rw [eq]
    exact h x
  rw [fact,pull_mul]
  exact (norm_mul_le (pull r D) (pull r S)).trans (mul_le_of_le_one_right (norm_nonneg (pull r D)) c)

end Passage
end FlagRecovery.Barrier
end

/-! ### AxialMap -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}

variable (b : OrthonormalBasis (Fin n) ℝ E)

def axial (s : ℕ → ℝ) : E →L[ℝ] E :=
  (b.toBasis.constr ℝ (fun i => s i • b i)).toContinuousLinearMap

theorem axial_at (s : ℕ → ℝ) (i : Fin n) : axial b s (b i) = s i • b i := by
  exact b.toBasis.constr_basis ℝ _ i

theorem axial_coord (s : ℕ → ℝ) (i : Fin n) (x : E) :
    ⟪b i, axial b s x⟫ = s i * ⟪b i, x⟫ := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum,inner_sum,sum_eq_single i]
  · rw [map_smul,axial_at,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.norm_eq_one,b.repr_apply_apply]
    ring
  · intro j _ h
    rw [map_smul,axial_at,real_inner_smul_right,real_inner_smul_right,
      b.inner_eq_zero (Ne.symm h),mul_zero,mul_zero]
  simp

theorem axial_norm (s : ℕ → ℝ) (x : E) :
    ‖axial b s x‖^2 = ∑ i : Fin n, s i ^ 2 * ⟪b i, x⟫ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right]
  exact sum_congr rfl fun i _ => by rw [axial_coord,Real.norm_eq_abs,sq_abs,mul_pow]

theorem axial_bound (s : ℕ → ℝ) {m : ℝ} (pm : 0 ≤ m)
    (bound : ∀ i : Fin n, |s i| ≤ m) (x : E) :
    ‖axial b s x‖ ≤ m * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [axial_norm,mul_pow,← b.sum_sq_norm_inner_right x,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,← sq_abs (s i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bound i) _) (sq_nonneg _)

end Passage
end FlagRecovery.Barrier
end

/-! ### PrincipalNorm -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}

variable (A : E →L[ℝ] E)

def principal (hn : finrank ℝ E = n) : OrthonormalBasis (Fin n) ℝ E :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis hn

theorem principal_norm (hn : finrank ℝ E = n) (x : E) :
    ‖A x‖ = ‖axial (principal A hn) A.toLinearMap.singularValues x‖ := by
  let b := principal A hn
  let T := A.toLinearMap
  have e (i : Fin n) : T.adjoint (T (b i)) = T.singularValues i ^ 2 • b i := by
    have v := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
    rw [T.sq_singularValues_fin hn]
    exact v
  suffices h : ‖A x‖ ^ 2 = ‖axial b T.singularValues x‖ ^ 2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [axial_norm,← real_inner_self_eq_norm_sq]
  change ⟪T x,T x⟫ = _
  conv_lhs => lhs;rw [← b.sum_repr x]
  rw [map_sum,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,real_inner_smul_left,← LinearMap.adjoint_inner_left T, e,
    real_inner_smul_left,b.repr_apply_apply]
  ring

end Passage
end FlagRecovery.Barrier
end

/-! ### SpikeMap -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}
variable (b : OrthonormalBasis (Fin n) ℝ E)

omit [FiniteDimensional ℝ E] in
theorem frame_ext {D F : E →L[ℝ] E} (e : ∀ i, D (b i) = F (b i)) :
    D = F := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← b.sum_repr x,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,e]

def spike (i : Fin n) (t : ℝ) :=
  stretch (b.toBasis.coord i).toContinuousLinearMap (b i) t

theorem spike_at (i j : Fin n) (t : ℝ) :
    spike b i t (b j) = (if i = j then t else 1) • b j := by
  have e : (b.toBasis.coord i).toContinuousLinearMap (b j) =
      if i = j then (1:ℝ) else 0 := by
    change b.toBasis.repr (b.toBasis j) i = _
    simp
  rw [spike,stretch_value,e]
  by_cases k : i = j
  · subst j
    simp [sub_smul]
  simp [k]

theorem reflect_spike (i : Fin n) (x : E) : ‖spike b i (-1) x‖ ≤ ‖x‖ := by
  let s := fun k : ℕ => if i.val = k then (-1:ℝ) else 1
  have e : spike b i (-1) = axial b s := by
    apply frame_ext b
    intro j
    simp only [spike_at,axial_at,s,Fin.val_inj]
  rw [e,← one_mul ‖x‖]
  exact axial_bound b s zero_le_one (by intro j; unfold s; split <;> simp) x

theorem spike_cost (i : Fin n) (r : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖pull r (spike b i t)‖ ≤ t :=
  stretch_bound r (reflect_spike b i) ht

end Passage
end FlagRecovery.Barrier
end

/-! ### ClippedAxes -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}
variable (b : OrthonormalBasis (Fin n) ℝ E)

def clip (s : ℕ → ℝ) (m : ℝ) (k i : ℕ) :=
  if i < k then s i else min m (s i)

theorem remove_clip {s : ℕ → ℝ} {m : ℝ} (pm : 0 < m)
    (i : Fin n) (h : m ≤ s i) :
    axial b (clip s m (i.val+1)) =
      axial b (clip s m i) * spike b i (s i/m) := by
  apply frame_ext b
  intro j
  rw [ContinuousLinearMap.mul_apply,spike_at,map_smul,axial_at,axial_at,smul_smul]
  congr 1
  by_cases eq : i = j
  · subst j
    simp [clip,min_eq_left h,pm.ne']
  have ne : i.val ≠ j.val := fun u => eq (Fin.ext u)
  rw [if_neg eq,one_mul]
  simp only [clip,show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem partial_bound {s : ℕ → ℝ} {m : ℝ} (pm : 0 < m) (hs : ∀ i : Fin n, 0 ≤ s i)
    (r k : ℕ) (hk : k ≤ n) (h : ∀ i < k, m ≤ s i) :
    ‖pull r (axial b (clip s m k))‖ ≤ (m^r) * ∏ i ∈ range k, (s i / m) := by
  induction k with
  | zero =>
    rw [range_zero,prod_empty,mul_one]
    apply pull_norm_bound r pm.le
    apply axial_bound _ _ pm.le
    intro i
    simp only [clip,Nat.not_lt_zero,if_false]
    rw [abs_of_nonneg (le_min pm.le (hs i))]
    exact min_le_left _ _
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have mk := h k (Nat.lt_succ_self k)
    rw [remove_clip b pm i mk,pull_mul,prod_range_succ,← mul_assoc,mul_comm _ (s k/m)]
    exact (norm_mul_le (pull r (spike b i (s k/m))) (pull r (axial b (clip s m k)))).trans
      (mul_le_mul (spike_cost b i r ((one_le_div pm).mpr mk))
        (ih (by omega) (fun j le => h j (by omega))) (norm_nonneg (pull r (axial b (clip s m k))))
          (div_nonneg (pm.le.trans mk) pm.le))

end Passage
end FlagRecovery.Barrier
end

/-! ### SingularProduct -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}
variable (b : OrthonormalBasis (Fin n) ℝ E)

theorem axial_exact (s : ℕ → ℝ) (anti : Antitone s)
    (pos : ∀ i < n, 0 < s i) (hr : r ≤ n) :
    ‖pull r (axial b s)‖ = ∏ i ∈ range r, s i := by
  apply le_antisymm
  · rcases r with _|q
    · simpa only [range_zero,prod_empty,pow_zero] using
        pull_norm_bound 0 (norm_nonneg (axial b s)) (axial b s).le_opNorm
    have pm := pos q (by omega)
    have le := partial_bound b pm (s := s) (fun i => (pos i i.isLt).le)
      (q+1) (q+1) hr (fun i h => anti (Nat.lt_succ_iff.mp h))
    have eq : clip s (s q) (q+1) = s := by
      funext i
      unfold clip
      split
      · rfl
      exact min_eq_right (anti (by omega))
    rw [eq,prod_div_distrib,prod_const,card_range,mul_div_cancel₀ _ (pow_ne_zero _ pm.ne')] at le
    exact le
  rw [← Fin.prod_univ_eq_prod_range]
  exact evaluation_bound b.toBasis (Fin.castLE hr) (Fin.castLE_injective hr)
    (fun i => s i) (fun i => axial_at b s (Fin.castLE hr i))

def singularProduct (r : ℕ) (D : E →L[ℝ] E) :=
  ∏ i ∈ range r, D.toLinearMap.singularValues i

theorem euclidean_volume {D : E →L[ℝ] E} (inj : Function.Injective D)
    (hr : r ≤ finrank ℝ E) : ‖pull r D‖ = singularProduct r D := by
  let B := axial (principal D rfl) D.toLinearMap.singularValues
  have eq : ∀ x, ‖D x‖ = ‖B x‖ := principal_norm D rfl
  have bi : Function.Injective B := by
    intro x y e
    apply inj
    apply sub_eq_zero.mp
    rw [← map_sub,← norm_eq_zero,eq,map_sub,e,sub_self,norm_zero]
  have id : ‖pull r D‖ = ‖pull r B‖ :=
    le_antisymm (pull_compare r bi (fun x => (eq x).le))
      (pull_compare r inj (fun x => (eq x).ge))
  rw [id]
  exact axial_exact (principal D rfl) _ D.toLinearMap.singularValues_antitone
    (D.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj) hr

end Passage
end FlagRecovery.Barrier
end

/-! ### VolumeRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}

variable {I : Type*} [Fintype I] {A : I → E →L[ℝ] E}

def singularCost (r : ℕ) (t : ℝ) (D : E →L[ℝ] E) :=
  singularProduct r D * D.toLinearMap.singularValues r ^ t

theorem singular_cost {D : E →L[ℝ] E} (hi : Function.Injective D)
    (h : r+1 ≤ finrank ℝ E) (t : ℝ) : exteriorCost r t D = singularCost r t D := by
  have pos := D.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp hi
  have p : 0 < singularProduct r D := prod_pos fun j hj => pos j ((mem_range.mp hj).trans_le
    (show r ≤ finrank ℝ E by omega))
  have e : singularProduct (r+1) D = singularProduct r D * D.toLinearMap.singularValues r :=
    prod_range_succ _ _
  rw [exteriorCost,euclidean_volume hi h,euclidean_volume hi (show r ≤ finrank ℝ E by omega),e,
    Real.log_mul p.ne' (pos r h).ne',singularCost,Real.rpow_def_of_pos (pos r h)]
  conv_rhs => lhs;rw [← Real.exp_log p]
  rw [← Real.exp_add,blend]
  congr 1
  ring

omit [Fintype I] [FiniteDimensional ℝ E] in
theorem pull_cylinder (A : I → E →L[ℝ] E) (r : ℕ) (w : List I) :
    pull r (cylinder A w) = prodOp (fun i => pull r (A i)) w := by
  induction w using List.reverseRecOn with
  | nil => simp [cylinder,pull_one,prodOp]
  | append_singleton w i ih => rw [cylinder_snoc,pull_mul,ih,snoc]

def volumeRate (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) :=
  sInf ((fun n : ℕ =>
    p.avg n (fun w => Real.log (singularProduct r (cylinder A w))) / n) '' Set.Ici 1)

theorem volume_rate (p : Law I) (hi : ∀ i, Function.Injective (A i))
    (h : r ≤ finrank ℝ E) :
    volumeRate p A r = exponent p (fun i => pull r (A i)) := by
  have e (n : ℕ) :
      p.avg n (fun w => Real.log (singularProduct r (cylinder A w))) =
        logmean p (fun i => pull r (A i)) n := by
    rw [← Law.avg_logOp]
    apply congrArg (p.avg n)
    funext w
    have hw : Function.Injective (cylinder A w) := by
      rw [cylinder_reverse]
      exact prod_inj hi _
    rw [← euclidean_volume hw h,pull_cylinder]
    rfl
  simp only [volumeRate,e,exponent]

end Passage
end FlagRecovery.Barrier
end

/-! ### EuclideanTest -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}

variable {I J : Type*} [Fintype I] {A : I → E →L[ℝ] E}
    {p : Law I} {t : ℝ} {v : I → J}

def singularRate (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  blend t (volumeRate p A r) (volumeRate p A (r+1))

def SingularSavings (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  let g := singularRate p A r t + p.entropy
  g < 0 ∨ (g = 0 ∧ ∃ w, singularCost r t (cylinder A w) < p.weight w)

def VisibleSavings (p : Law I) (v : I → J) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  let g := singularRate p A r t + conditionalEntropy p v
  g < 0 ∨ (g = 0 ∧ ∃ w, singularCost r t (cylinder A w) < conditionalWord p v w)

omit [Fintype I] in
theorem euclidean_cylinder (hi : ∀ i, Function.Injective (A i))
    (h : r+1 ≤ finrank ℝ E) (t : ℝ) (w : List I) :
    exteriorCost r t (cylinder A w) = singularCost r t (cylinder A w) := by
  rw [cylinder_reverse]
  exact singular_cost (prod_inj hi _) h t

theorem singular_test (hi : ∀ i, Function.Injective (A i))
    (h : r+1 ≤ finrank ℝ E) :
    SingularSavings p A r t ↔ FractionalSavings p A r t := by
  simp only [SingularSavings,FractionalSavings,singularRate,fractionalRate,
    euclidean_cylinder hi h,volume_rate p hi h,
    volume_rate p hi (show r ≤ finrank ℝ E by omega)]

theorem visible_test (hi : ∀ i, Function.Injective (A i))
    (h : r+1 ≤ finrank ℝ E) :
    VisibleSavings p v A r t ↔ ObservedSavings p v A r t := by
  simp only [VisibleSavings,ObservedSavings,singularRate,observedRate,
    euclidean_cylinder hi h,volume_rate p hi h,
    volume_rate p hi (show r ≤ finrank ℝ E by omega)]

end Passage
end FlagRecovery.Barrier
end

/-! ### FirstExponent -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}

theorem one_volume [Nontrivial E] (D : E →L[ℝ] E) :
    singularProduct 1 D = ‖D‖ := by
  let T := D.toLinearMap
  let b := principal D rfl
  let j : Fin (finrank ℝ E) := ⟨0,finrank_pos⟩
  simp only [singularProduct,prod_range_one]
  change T.singularValues 0 = ‖D‖
  have q := T.singularValues_nonneg 0
  apply le_antisymm
  · have h := D.le_opNorm (b j)
    rw [principal_norm D rfl,b.norm_eq_one,mul_one,axial_at,norm_smul,Real.norm_eq_abs,
      b.norm_eq_one,mul_one] at h
    exact (le_abs_self _).trans h
  apply D.opNorm_le_bound q
  intro x
  rw [principal_norm D rfl]
  apply axial_bound _ _ q
  intro i
  rw [abs_of_nonneg (T.singularValues_nonneg i)]
  exact T.singularValues_antitone (Nat.zero_le _)

variable {I : Type*} [Fintype I] {A : I → E →L[ℝ] E}

theorem first_rate [Nontrivial E] (p : Law I) (A : I → E →L[ℝ] E) :
    volumeRate p A 1 = exponent p A := by
  have e (n : ℕ) : p.avg n (fun w => Real.log ‖cylinder A w‖) = logmean p A n := by
    rw [← Law.avg_logOp]
    simpa only [cylinder_reverse,logOp,height] using p.avg_reverse n (logOp A)
  simp only [volumeRate,one_volume,e,exponent]

end Passage
end FlagRecovery.Barrier
end

/-! ### SingularCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r : ℕ}
variable {I J : Type*} [Fintype I] {A : I → E →L[ℝ] E}
    {p : Law I} {t : ℝ} {v : I → J}

open MeasureTheory Measure Address
open scoped ENNReal

variable [MeasurableSpace E] [BorelSpace E]

theorem SingularSavings.carrier (hr : r+1 ≤ finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (h : SingularSavings p A r t) :
    ∃ c > 0, ∀ (b : I → E) (μ : Measure E) [IsProbabilityMeasure μ],
      Stationary μ p A b →
        ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧ μ (⋃ j, X j)ᶜ = 0 ∧
          Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 :=
  ((singular_test (inverse_letters A onto) hr).mp h).uniform_carrier hr ht onto

variable [MeasurableSpace J] [MeasurableSingletonClass J]

theorem VisibleSavings.common (hr : r+1 ≤ finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (h : VisibleSavings p v A r t) :
    ∃ c > 0, ∀ (b : I → E) (μ : Measure ((ℕ → J) × E)) [IsProbabilityMeasure μ],
      JointStationary μ p v A b → CommonNullSet μ (r+t) c :=
  ((visible_test (inverse_letters A onto) hr).mp h).common hr ht onto

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    (q : Measure I) [IsProbabilityMeasure q] (hq : ∀ i, 0 < q.real {i})
    (v : I → J) (A : I → E →L[ℝ] E)

attribute [local instance] jointSeries_finite

theorem visible_series [StandardBorelSpace E] (hr : r+1 ≤ finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (neg : volumeRate (law q hq) A 1 < 0)
    (test : VisibleSavings (law q hq) v A r t) :
    ∃ c > 0, ∀ b, CommonNullSet (jointSeries q v A b) (r+t) c ∧
      ∀ᵐ ω ∂(jointSeries q v A b).fst,
      ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
        (jointSeries q v A b).condKernel ω (⋃ j, X j)ᶜ = 0 ∧
        Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  rw [first_rate] at neg
  obtain ⟨c,pc,h⟩ := test.common hr ht onto
  refine ⟨c,pc,fun b => ?_⟩
  have lim := average_limit q hq b (inverse_letters A onto) neg
  obtain ⟨prob,stat⟩ := lim.joint q hq v A b
  exact ⟨h b _ stat,(h b _ stat).conditional⟩

end Passage
end FlagRecovery.Barrier
end
