import TriangularProducts

/-!
## One triangular splitting without a bounded alphabet

The extension estimate for a finite word only needs the off-diagonal
blocks at its own letters. Freezing the other letters lets us use the
existing extension estimate at any alphabet and at moving slopes.
-/

noncomputable section
namespace FlagRecovery.Barrier.Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

namespace Extension

def reindex (e : Extension T R Q) {J : Type*} (g : J → I) :
    Extension (T ∘ g) (R ∘ g) (Q ∘ g) where
  fst := e.fst
  snd := e.snd
  left := e.left
  right := e.right
  left_id := e.left_id
  right_id := e.right_id
  split := e.split
  on_left j := e.on_left (g j)
  on_right j := e.on_right (g j)

theorem fixedWord {g : I → I} (T : I → V →L[ℝ] V) {w : List I}
    (fix : ∀ i ∈ w, g i = i) : prodOp (T ∘ g) w = prodOp T w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [prodOp, ih (fun j h => fix j (List.mem_cons_of_mem i h)),
      Function.comp_apply, fix i List.mem_cons_self]

theorem finite_jump (e : Extension T R Q) {g C A B : ℝ} (pg : 0 < g)
    (pc : 0 ≤ C) (pa : 1 ≤ A) (pb : 1 ≤ B) (w : List I) (len : 0 < w.length)
    (jump : ∀ i ∈ w, g * ‖e.off i‖ ≤ C)
    (tail : ∀ u v, w = u++v → g^v.length * ‖prodOp R v‖ ≤ A)
    (front : ∀ u v, w = u++v → g^u.length * ‖prodOp Q u‖ ≤ B) :
    g^w.length * ‖prodOp T w‖ ≤ w.length * e.loss C * A * B := by
  classical
  let z := w.get ⟨0, len⟩
  let f : I → I := fun i => if i ∈ w then i else z
  have fix : ∀ i ∈ w, f i = i := fun i h => if_pos h
  have j (i : I) : g * ‖(e.reindex f).off i‖ ≤ C := by
    apply jump (f i)
    by_cases h : i ∈ w
    · rwa [fix i h]
    · simp [f, h, z]
  rw [← fixedWord T fix]
  apply (e.reindex f).walk_est pg pc pa pb j w len
  · intro u v h
    rw [fixedWord R (g := f) (w := v) (fun i hi =>
      fix i (by rw [h]; exact List.mem_append_right _ hi))]
    exact tail u v h
  · intro u v h
    rw [fixedWord Q (g := f) (w := u) (fun i hi =>
      fix i (by rw [h]; exact List.mem_append_left _ hi))]
    exact front u v h

theorem loss_mul (e : Extension T R Q) {t : ℝ} (ht : 1 ≤ t) (c : ℝ) :
    e.loss (t * c) ≤ t * e.loss c := by
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 1 + ‖e.left‖ * ‖e.fst‖ + ‖e.right‖ * ‖e.snd‖)]

variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

/-- All logarithms here use the natural base. The last two error terms
are the positive envelope of a single letter and the absolute slope. -/
theorem moving_slope (e : Extension T R Q)
    (inj : ∀ i, Function.Injective (T i))
    (ri : ∀ i, Function.Injective (R i)) (qi : ∀ i, Function.Injective (Q i)) :
    ∃ D ≥ 0, ∀ (w : List I) (_ : 0 < w.length) (r A B N : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ N →
      (∀ i ∈ w, height (T i) ≤ N) →
      (∀ u v, w = u++v → height (prodOp R v) ≤ v.length * r + A) →
      (∀ u v, w = u++v → height (prodOp Q u) ≤ u.length * r + B) →
      height (prodOp T w) ≤ w.length * r + Real.log w.length + D + N + |r| + A + B := by
  let c := ‖e.fst‖ * ‖e.right‖
  have pc : 0 ≤ c := by unfold c; positivity
  have pl := e.loss_ge pc
  refine ⟨Real.log (e.loss c), Real.log_nonneg pl, ?_⟩
  intro w len r A B N pa pb pn jumps tails fronts
  let t := Real.exp (N + |r|)
  have ht : 1 ≤ t := Real.one_le_exp (by positivity)
  have j (i) (hi : i ∈ w) : Real.exp (-r) * ‖e.off i‖ ≤ t * c := by
    have op : ‖T i‖ ≤ Real.exp N := by
      rw [← Real.exp_log (norm_pos_iff.mpr (inj_nonzero (inj i)))]
      exact Real.exp_le_exp.mpr (jumps i hi)
    have ofb : ‖e.off i‖ ≤ ‖e.fst‖ * (‖T i‖ * ‖e.right‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    calc
      _ ≤ Real.exp |r| * (‖e.fst‖ * (Real.exp N * ‖e.right‖)) := by
        apply mul_le_mul (Real.exp_le_exp.mpr (neg_le_abs r)) _ (norm_nonneg _) (Real.exp_pos _).le
        exact ofb.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right op (norm_nonneg _)) (norm_nonneg _))
      _ = _ := by unfold t c; rw [Real.exp_add]; ring
  have a := e.finite_jump (Real.exp_pos _) (mul_nonneg (zero_le_one.trans ht) pc)
    (Real.one_le_exp pa) (Real.one_le_exp pb) w len j
  have htail (u v : List I) (h : w = u++v) :
      Real.exp (-r) ^ v.length * ‖prodOp R v‖ ≤ Real.exp A := by
    rw [← unfold_bill ri, Real.exp_le_exp, bill]
    linarith [tails u v h]
  have hfront (u v : List I) (h : w = u++v) :
      Real.exp (-r) ^ u.length * ‖prodOp Q u‖ ≤ Real.exp B := by
    rw [← unfold_bill qi, Real.exp_le_exp, bill]
    linarith [fronts u v h]
  have g := a htail hfront
  rw [← unfold_bill inj] at g
  have h : bill T (-r) w ≤ Real.log w.length + (N + |r|) + Real.log (e.loss c) + A + B := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity), Real.exp_log (zero_lt_one.trans_le pl)]
    have hh := e.loss_mul ht c
    rw [mul_assoc (w.length:ℝ) t (e.loss c)]
    exact g.trans (by gcongr)
  rw [bill] at h
  linarith

end Extension
end FlagRecovery.Barrier.Passage
end
