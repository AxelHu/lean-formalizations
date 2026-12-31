import Fibres.SmallBalls
import Fibres.Selection

/-! # Stationary reference updates and fresh tails -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section Rebase

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

def update (R : Ξ × A → Ξ) : ∀ n, Ξ → (Fin n → A) → Ξ
  | 0, z, _ => z
  | n+1, z, w => update R n (R (z,w 0)) (fun i ↦ w i.succ)

lemma update_m (hR : Measurable R) (n : ℕ) :
    Measurable (fun x : Ξ × (Fin n → A) ↦ update R n x.1 x.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact ih.comp ((hR.comp (measurable_fst.prodMk
      ((measurable_pi_apply 0).comp measurable_snd))).prodMk
      (show Measurable (fun x : Ξ × (Fin (n+1) → A) ↦ fun i : Fin n ↦ x.2 i.succ) from
        measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd))

lemma at_word (hR : Measurable R) (n : ℕ) (z : Ξ) : Measurable (update R n z) :=
  (update_m hR n).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem along (R : Ξ × A → Ξ) (n : ℕ) (x : Ξ × (ℕ → A)) :
    (walk R)^[n] x = (update R n x.1 (takeWord n x.2),tailSeq n x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    apply Prod.ext
    · rfl
    funext j
    change x.2 (j+n+1) = x.2 (j+(n+1))
    rw [add_assoc]

variable [StandardBorelSpace A] [Nonempty A]

theorem refresh (hR : Measurable R) (hs : (ν.prod p).map R = ν) (n : ℕ) :
    MeasurePreserving
      (fun x : Ξ × (ℕ → A) ↦ (update R n x.1 (takeWord n x.2),tailSeq n x.2))
      (ν.prod (iid p)) (ν.prod (iid p)) := by
  have h : MeasurePreserving (walk R) (ν.prod (iid p)) (ν.prod (iid p)) :=
    ⟨measurable_walk hR,walk_preserving hR hs⟩
  rw [← funext (along R n)]
  exact h.iterate n

end Rebase

section RealWord

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

variable [StandardBorelSpace A] [Nonempty A]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × (ℕ → A) → Z} {r t D η : ℝ} {M : ℝ≥0∞}

def fresh (R : Ξ × A → Ξ) (n : ℕ) (x : Ξ × (ℕ → A)) :=
  (update R n x.1 (takeWord n x.2),tailSeq n x.2)

def observed (R : Ξ × A → Ξ) (f : Ξ × (ℕ → A) → Y) (n : ℕ) (z : Ξ) (w : ℕ → A) :=
  (takeWord n w,f (fresh R n (z,w)))

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] in
@[fun_prop] theorem observed_m (hR : Measurable R) (hf : Measurable f) (n : ℕ) (z : Ξ) :
    Measurable (observed R f n z) :=
  (inquire_m (at_word hR n z) hf).comp ((measurable_takeWord n).prodMk (measurable_tailSeq n))

variable {S : Set (ℕ → A)} {d : (ℕ → A) → Z}

theorem small_given_word (hR : Measurable R) (hf : Measurable f) (hT : Measurable T)
    (hr : 0 < r) (hs : ∀ w ∈ S, fresh R n (z,w) ∈ safe (iid p) f T r M)
    (hd : ∀ w ∈ S, d w = T (fresh R n (z,w))) :
    ∀ᵐ a ∂(iid p).map (observed R f n z), ∀ y : Z,
      posterior (iid p) (observed R f n z) id a {x ∈ S | dist (d x) y ≤ r} ≤ M := by
  obtain ⟨ν,hν,he⟩ := split_iid p n
  exact small_fibres (at_word hR n z) hf hT
    (show MeasurePreserving _ _ (ν.prod (iid p)) from
      ⟨(measurable_takeWord n).prodMk (measurable_tailSeq n),he⟩) rfl hr hs hd

theorem small_word (hR : Measurable R) (hT : Measurable T)
    (hr : 0 < r) (hs : ∀ w ∈ S, fresh R n (z,w) ∈ safe (iid p) (fun _ ↦ ()) T r M)
    (hd : ∀ w ∈ S, d w = T (fresh R n (z,w))) :
    ∀ᵐ a ∂(iid p).map (takeWord n), ∀ y : Z,
      posterior (iid p) (takeWord n) id a {x ∈ S | d x ∈ ball y r} ≤ M := by
  obtain ⟨ν,hν,he⟩ := split_iid p n
  exact past_small (at_word hR n z) hT
    (show MeasurePreserving _ _ (ν.prod (iid p)) from
      ⟨(measurable_takeWord n).prodMk (measurable_tailSeq n),he⟩) rfl hr hs hd

end RealWord

section Events

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

variable [StandardBorelSpace A] [Nonempty A]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × (ℕ → A) → Z} {r t D η : ℝ} {M : ℝ≥0∞}
variable {N : ℕ → ℕ}

def guarded (p : Measure A) [IsProbabilityMeasure p] (R : Ξ × A → Ξ)
    (f : Ξ × (ℕ → A) → Y) (T : Ξ × (ℕ → A) → Z) (t b : ℝ) (n : ℕ) :=
  fresh R n ⁻¹' safe (iid p) f T (Mesh.depth t n) (mass (b*n))

theorem guarded_m (hR : Measurable R) (hf : Measurable f) (hT : Measurable T)
    (t b : ℝ) (n : ℕ) : MeasurableSet (guarded p R f T t b n) := by
  have ha : Measurable (fresh R n) := by
    rw [show fresh R n = (walk R)^[n] from (funext (along R n)).symm]
    exact (measurable_walk hR).iterate n
  exact ha (safe_m hf hT _ _)

theorem guarded_large (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hf : Measurable f) (hT : Measurable T)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Local (iid p) f T D x) (ht : 0 < t) (he : 0 < η) :
    Mesh.Large (ν.prod (iid p)) (guarded p R f T t (η-D*t)) :=
  (safe_large hf hT hl ht he).pull (refresh hR hs)

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem guarded_mono {x y b c : ℝ} (h : x ≤ y) (h' : b ≤ c) (n : ℕ) :
    guarded p R f T x b n ⊆ guarded p R f T y c n := by
  intro w hw
  refine le_trans (measure_mono ?_ |>.trans hw) (ENNReal.ofReal_le_ofReal
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg n))))
  intro w' hw'
  exact lt_of_lt_of_le hw' (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))) (by norm_num))

end Events

section Sweep

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

variable [StandardBorelSpace A] [Nonempty A]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × (ℕ → A) → Z} {r t D η : ℝ} {M : ℝ≥0∞}
variable {N : ℕ → ℕ}
variable {ι : Type*} [Countable ι] {S : ι → ℕ → Set (Ξ × (ℕ → A))}

def Projected (p : Measure A) [IsProbabilityMeasure p] (R : Ξ × A → Ξ)
    (T : Ξ × (ℕ → A) → Z) (t D : ℝ) (N : ℕ → ℕ) (z : Ξ) : Prop :=
  ∀ η : ℝ, 0 < η → Mesh.Large (iid p) (fun i ↦ Prod.mk z ⁻¹'
    guarded p R (fun _ ↦ ()) T (t+η) (η-D*(t+η)) (N i))

/-- At a single fixed reference, the larger radius and smaller mass
of a rational test can be used for the real test. -/
theorem project_all (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hT : Measurable T)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ T (x.1,w)) D x.2)
    (ht : 0 ≤ t) (hS : ∀ j, Mesh.Large (ν.prod (iid p)) (S j)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ᵐ z ∂ν, Projected p R T t D N z ∧
        ∀ j, Mesh.Large (iid p) (fun i ↦ Prod.mk z ⁻¹' S j (N i)) := by
  let V := fun b : {x : ℚ // 0 < (x : ℝ)} ↦
    guarded p R (fun _ ↦ ()) T (t+b.val) ((b.val:ℝ)/2 - D*(t+b.val))
  have hv (b) : Mesh.Large (ν.prod (iid p)) (V b) :=
    (projection_large hT hl (add_pos_of_nonneg_of_pos ht b.property)
      (half_pos b.property)).pull (refresh hR hs)
  obtain ⟨N,hN,hm⟩ := common (S := Sum.elim V S) (by
    rintro (b|j)
    · exact hv b
    · exact hS j)
  refine ⟨N,hN,?_⟩
  filter_upwards [hm] with z hz
  refine ⟨?_,fun j ↦ hz (.inr j)⟩
  intro η hη
  obtain ⟨b,hb,hb',hu⟩ := inner_tolerance D t hη
  apply enlarge (hz (.inl ⟨b,hb⟩))
  · exact fun i ↦ (measurable_const.prodMk measurable_id) (guarded_m hR measurable_const hT _ _ _)
  exact fun i ↦ preimage_mono (guarded_mono (add_le_add_right hb'.le t) hu (N i))

end Sweep

end Fibres
end
