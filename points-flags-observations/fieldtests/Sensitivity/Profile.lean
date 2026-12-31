import Sensitivity.Sensitivity

/-! # Logarithms of minors and the triangular cocycle -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open Matrix

section Profile

variable {I : Type*} [Fintype I] [LinearOrder I]
/-- Logarithmic size in every leading exterior degree. -/
def height (P : Basis I) (i : I) : ℝ :=
  log ‖flat (compound (level i) P.val)‖

def before (i : I) : Finset I := Finset.univ.filter (· < i)

def prior (f : I → ℝ) (i : I) : ℝ :=
  if h : (before i).Nonempty then f ((before i).max' h) else 0

def profile (P : Basis I) (i : I) : ℝ := height P i - prior (height P) i

def volumeLog (D : Basis I) (i : I) := log |lead D.val i|

def diagLog (D : Basis I) (i : I) := log |D.val i i|

theorem prefix_prod {D : Basis I} (h : Upper D.val) (i : I) :
    lead D.val i = ∏ j ∈ (initial i).val, D.val j j := by
  rw [lead,principal _ (fun k _ l _ => h k l)]
  let f := powersetCard.ofFinEmbEquiv.symm (initial i)
  refine Finset.prod_bij (fun j _ => f j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (initial i) _).mp ⟨j,rfl⟩
  · exact fun _ _ _ _ he => f.injective he
  intro j hj
  obtain ⟨a,ha⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (initial i) j).mpr hj
  exact ⟨a,Finset.mem_univ _,ha⟩

theorem previous (i : I) (h : (before i).Nonempty) :
    (initial ((before i).max' h)).val = before i := by
  have hmax := Finset.max'_mem (before i) h
  have hlt := (Finset.mem_filter.mp hmax).2
  ext j
  change j ∈ initial ((before i).max' h) ↔ j ∈ before i
  rw [initial_mem]
  exact ⟨fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans_lt hlt⟩,
    fun hj => Finset.le_max' _ _ hj⟩

theorem subtract_volume {D : Basis I} (h : Upper D.val) (i : I) :
    volumeLog D i - prior (volumeLog D) i = diagLog D i := by
  have he : (initial i).val = insert i (before i) := by
    ext j
    change j ∈ initial i ↔ j ∈ insert i (before i)
    rw [initial_mem,Finset.mem_insert]
    simp [before,le_iff_eq_or_lt]
  have hi : i ∉ before i := by simp [before]
  unfold prior volumeLog diagLog
  rw [prefix_prod h,he,Finset.prod_insert hi]
  split
  next h' =>
    rw [prefix_prod h,previous i h',abs_mul,log_mul (abs_ne_zero.mpr (h.nonzero i))
      (abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => h.nonzero j))]
    ring
  next h' =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h',Finset.prod_empty,mul_one,sub_zero]

end Profile

section Height

variable {I : Type*} [Fintype I] [LinearOrder I]
theorem log_between {u v a b : ℝ} (hv : 0 < v) (hb : 0 ≤ b)
    (h : u ≤ a*v) (g : v ≤ b*u) : |log u - log v| ≤ max (log a) (log b) := by
  have hu : 0 < u := pos_of_mul_pos_right (hv.trans_le g) hb
  have ha : 0 < a := pos_of_mul_pos_left (hu.trans_le h) hv.le
  have hb' : 0 < b := pos_of_mul_pos_left (hv.trans_le g) hu.le
  have hl := log_le_log hu h
  have hr := log_le_log hv g
  rw [log_mul ha.ne' hv.ne'] at hl
  rw [log_mul hb'.ne' hu.ne'] at hr
  exact abs_le.mpr ⟨by linarith [le_max_right (log a) (log b)],
    by linarith [le_max_left (log a) (log b)]⟩

theorem height_control (i : I) (b : ℝ) (hb : 1 ≤ b) :
    ∃ K : ℝ, ∀ P U V : Basis I, Bound U.val b → Bound V.val b →
      Bound (V⁻¹).val b → Witness i b P U → Upper (V⁻¹*P*U : Basis I).val →
      |height P i - volumeLog (V⁻¹*P*U) i| ≤ K := by
  let C := (level i).factorial * b^(level i)
  let d := (Fintype.card (Grade I (level i)) : ℝ)
  refine ⟨max (log (b*C)) (log (d*(d*C)*C)),?_⟩
  intro P U V hu hv hv' hw ht
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hc : 0 ≤ C := by unfold C; positivity
  apply log_between (abs_pos.mpr (ht.lead_ne i)) (by positivity)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨s,t⟩
    exact matrix_bound hb' hv hw ht s t
  have hP : Bound (compound (level i) P.val) ‖flat (compound (level i) P.val)‖ :=
    fun a k => norm_le_pi_norm (flat (compound (level i) P.val)) (a,k)
  have hh := ((hv'.compound (level i)).mul hP).mul (hu.compound (level i))
  rw [← compound_mul,← compound_mul,← Units.val_mul,← Units.val_mul] at hh
  refine (hh (initial i) (initial i)).trans_eq ?_
  unfold d C
  ring

end Height

section Compare

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
theorem compare_profile (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Controlled (iid p) (fun b n w => ∀ i,
      |profile (P n (takeWord n w)) i - diagLog (triangle P F n w) i| ≤ b) := by
  have heights : Controlled (iid p) (fun b n w => ∀ i,
      |height (P n (takeWord n w)) i - volumeLog (triangle P F n w) i| ≤ b) := by
    apply Controlled.all
    intro i
    apply ((h.frames.both (h.compare hT ht i)).both (Controlled.of_ae h.triangular)).lift
    intro b hb
    obtain ⟨K,hk⟩ := height_control i b hb
    refine ⟨K,?_⟩
    rintro n w ⟨⟨⟨hv,hv',hu,_⟩,hw⟩,ht'⟩ c hc
    exact (hk _ _ _ hu hv hv' hw ht').trans hc
  apply (heights.both (Controlled.of_ae h.triangular)).lift
  intro b hb
  refine ⟨2*b,?_⟩
  rintro n w ⟨h₁,h₂⟩ c hc i
  rw [profile,← subtract_volume h₂ i]
  have hi := abs_le.mp (h₁ i)
  unfold prior
  split
  next h' =>
    have hj := abs_le.mp (h₁ ((before i).max' h'))
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith

end Compare

section Add

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {G A : Type*} [Group G] {g : G → Basis I} {L : A → G}
    {F : (ℕ → A) → Basis I}
theorem join_position (L : A → G) (i k : ℕ) (w : ℕ → A) :
    position L (takeWord (i+k) w) =
      position L (takeWord i w) * position L (takeWord k (tailSeq i w)) := by
  unfold position
  rw [List.ofFn_add,List.prod_append]
  simp only [takeWord,tailSeq,Fin.val_castLE,Fin.val_natAdd,add_comm i]

theorem lift_log (hg : Lifts g) (a b : G) (U V W : Basis I)
    (h : Upper (V⁻¹ * g a * U : Basis I).val)
    (k : Upper (U⁻¹ * g b * W : Basis I).val) (i : I) :
    diagLog (V⁻¹ * g (a*b) * W) i =
      diagLog (V⁻¹ * g a * U) i + diagLog (U⁻¹ * g b * W) i := by
  let P := V⁻¹ * g a * U
  let Q := U⁻¹ * g b * W
  have hm : (P.val * Q.val) i i = P.val i i * Q.val i i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single i
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj|hj
      · rw [show P.val i j = 0 from h _ _ hj,zero_mul]
      rw [show Q.val j i = 0 from k _ _ hj,mul_zero]
    simp
  have he : P*Q = V⁻¹*(g a*g b)*W := by
    unfold P Q
    simp only [_root_.mul_assoc,mul_inv_cancel_left]
  have hs : |(V⁻¹ * g (a*b) * W : Basis I).val i i| = |(P.val*Q.val) i i| := by
    rw [← Units.val_mul,he,Units.val_mul,Units.val_mul,Units.val_mul,
      Units.val_mul,Units.val_mul]
    rcases hg.mul a b with hp|hp
    · rw [hp]
    rw [hp,mul_neg,neg_mul,neg_apply,abs_neg]
  rw [diagLog,hs,hm,abs_mul,log_mul (abs_ne_zero.mpr (h.nonzero i))
    (abs_ne_zero.mpr (k.nonzero i))]
  rfl

theorem log_add (hg : Lifts g) {i k : ℕ} {w : ℕ → A}
    (h : Upper (triangle (Walk g L) F i w).val)
    (h' : Upper (triangle (Walk g L) F k (tailSeq i w)).val) (j : I) :
    diagLog (triangle (Walk g L) F (i+k) w) j =
      diagLog (triangle (Walk g L) F i w) j +
      diagLog (triangle (Walk g L) F k (tailSeq i w)) j := by
  have he : tailSeq (i+k) w = tailSeq k (tailSeq i w) := by
    funext a
    simp only [tailSeq]
    congr 1
    omega
  unfold triangle Walk
  simp only [Function.comp_apply,join_position,he]
  exact lift_log hg _ _ _ _ _ h h' j

end Add

end LocalTest.Masked.Sensitivity
end
