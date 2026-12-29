import SharpTrace

/-!
## Two-sided moment bounds descend to both diagonal factors

The same complement is used to compress a matrix and its inverse.
On the invariant space the compressed inverse is initially a left
inverse, and on the quotient it is initially a right inverse.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp

variable {I G V X Y : Type*} [TopologicalSpace I] [MeasurableSpace I]
  [Group G] {p : Measure I} {q : I → G} {m : I → ℝ}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def toll (m : I → ℝ) (u : List I) := (u.map m).sum

structure TwoSided (A : V →L[ℝ] V) (c : ℝ) : Prop where
  inj : Function.Injective A
  up : height A ≤ c
  back : ∃ B : V →L[ℝ] V, Function.Injective B ∧ B * A = 1 ∧ height B ≤ c

def Controlled (m : I → ℝ) (T : Loop p q → V →L[ℝ] V) :=
  ∃ C : ℝ, ∀ u, TwoSided (T u) (toll m u.val + C)

variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

theorem TwoSided.mul {A B : V →L[ℝ] V} {a b : ℝ} (left : TwoSided A a)
    (right : TwoSided B b) : TwoSided (A*B) (a+b) := by
  obtain ⟨U,ui,ua,cu⟩ := left.back
  obtain ⟨R,ri,rb,cr⟩ := right.back
  refine ⟨left.inj.comp right.inj,(comp_log left.inj right.inj).trans
    (add_le_add left.up right.up),R*U,ri.comp ui,?_,?_⟩
  · rw [mul_assoc,← mul_assoc U,ua,one_mul,rb]
  · exact (comp_log ri ui).trans (by linarith)

omit [TopologicalSpace I] [MeasurableSpace I] in
theorem controlled_word {A : I → V →L[ℝ] V} (h : ∀ i, TwoSided (A i) (m i)) (u : List I) :
    TwoSided (prodOp A u) (toll m u) := by
  induction u with
  | nil =>
    have inj : Function.Injective (1 : V →L[ℝ] V) := Function.injective_id
    have up : height (1 : V →L[ℝ] V) ≤ toll m [] := by simp [toll,height]
    exact ⟨inj,up,1,inj,one_mul _,up⟩
  | cons i u ih =>
    rw [prodOp,show toll m (i::u) = toll m u + m i by simp [toll,add_comm]]
    exact ih.mul (h i)

def clip (f : V →L[ℝ] X) (g : X →L[ℝ] V) (A : V →L[ℝ] V) :=
  f.comp (A.comp g)

def clipCost (f : V →L[ℝ] X) (g : X →L[ℝ] V) :=
  Real.log (1 + ‖f‖ * ‖g‖)

theorem clip_bound (f : V →L[ℝ] X) (g : X →L[ℝ] V) (A : V →L[ℝ] V)
    (inj : Function.Injective A) (out : Function.Injective (clip f g A)) :
    height (clip f g A) ≤ height A + clipCost f g := by
  have le : ‖clip f g A‖ ≤ ‖A‖ * (1 + ‖f‖ * ‖g‖) := calc
    _ ≤ ‖f‖ * ‖A.comp g‖ := f.opNorm_comp_le _
    _ ≤ ‖f‖ * (‖A‖ * ‖g‖) := mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _)
    _ ≤ _ := by nlinarith only [norm_nonneg A]
  have h := Real.log_le_log (norm_pos_iff.mpr (inj_nonzero out)) le
  rwa [Real.log_mul (norm_pos_iff.mpr (inj_nonzero inj)).ne' (by positivity)] at h

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {T : Loop p q → V →L[ℝ] V} {R : Loop p q → X →L[ℝ] X}
    {Q : Loop p q → Y →L[ℝ] Y}

omit [Nontrivial V] in
theorem right_cancel {A B : V →L[ℝ] V} (inj : Function.Injective A) (h : B*A = 1) :
    A*B = 1 := by
  have onto := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  ext v
  obtain ⟨x,hx⟩ := onto v
  change A x = v at hx
  rw [← hx,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply B A,h]
  rfl

omit [Nontrivial V] [FiniteDimensional ℝ V] in
theorem inj_of_inv {A B : V →L[ℝ] V} (h : B*A = 1) : Function.Injective A := by
  intro x y eq
  simpa only [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.one_apply] using
    congrArg B eq

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem Controlled.left (h : Controlled m T) (e : Extension T R Q) : Controlled m R := by
  obtain ⟨C,b⟩ := h
  have ri := e.inj_left (fun i => (b i).inj)
  refine ⟨C + clipCost e.fst e.left,?_⟩
  intro u
  obtain ⟨U,ui,inv,up⟩ := (b u).back
  have val : clip e.fst e.left (T u) = R u := by
    ext x
    simp only [clip,ContinuousLinearMap.comp_apply,e.on_left,e.left_id]
  have left : clip e.fst e.left U * R u = 1 := by
    ext x
    rw [ContinuousLinearMap.mul_apply,clip,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,← e.on_left,← ContinuousLinearMap.mul_apply U,inv,
      ContinuousLinearMap.one_apply,e.left_id]
    rfl
  have bi := inj_of_inv (right_cancel (ri u) left)
  refine ⟨ri u,?_,_,bi,left,?_⟩
  · rw [← val,← add_assoc]
    exact (clip_bound _ _ _ (b u).inj (by rw [val]; exact ri u)).trans
      (add_le_add (b u).up le_rfl)
  · rw [← add_assoc]
    exact (clip_bound _ _ _ ui bi).trans (add_le_add up le_rfl)

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem Controlled.right (h : Controlled m T) (e : Extension T R Q) : Controlled m Q := by
  obtain ⟨C,b⟩ := h
  have qi := e.inj_right (fun i => (b i).inj)
  refine ⟨C + clipCost e.snd e.right,?_⟩
  intro u
  obtain ⟨U,ui,inv,up⟩ := (b u).back
  have val : clip e.snd e.right (T u) = Q u := by
    ext x
    simp only [clip,ContinuousLinearMap.comp_apply,e.on_right,e.right_id]
  have right : Q u * clip e.snd e.right U = 1 := by
    ext x
    rw [ContinuousLinearMap.mul_apply,clip,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,← e.on_right,← ContinuousLinearMap.mul_apply (T u),
      right_cancel (b u).inj inv,ContinuousLinearMap.one_apply,e.right_id]
    rfl
  have bi := inj_of_inv right
  refine ⟨qi u,?_,_,bi,right_cancel bi right,?_⟩
  · rw [← val,← add_assoc]
    exact (clip_bound _ _ _ (b u).inj (by rw [val]; exact qi u)).trans
      (add_le_add (b u).up le_rfl)
  · rw [← add_assoc]
    exact (clip_bound _ _ _ ui bi).trans (add_le_add up le_rfl)

end FlagRecovery.Barrier.Passage.Sharp
end
