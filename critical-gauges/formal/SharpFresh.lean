import SharpJoint

/-!
## Independence after a deterministic prefix

Everything is formulated for the original infinite product measure. The
same statements work for non-atomic letters and empty initial prefixes.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I : Type*} [MeasurableSpace I]
    {p : Measure I} [IsProbabilityMeasure p]
    {A B : Set (ℕ → I)} {n : ℕ}

def rest (n : ℕ) (u : ℕ → I) (i : ℕ) := u (i+n)

theorem measurable_rest (n : ℕ) : Measurable (rest (I := I) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i+n)

omit [MeasurableSpace I] in
theorem rest_more (n : ℕ) (i : I) (u : ℕ → I) :
    rest (n+1) (prepend i u) = rest n u := rfl

omit [MeasurableSpace I] in
theorem rest_add (n m : ℕ) (u : ℕ → I) :
    rest (n+m) u = rest m (rest n u) := by
  ext i
  simp only [rest]
  congr 1
  omega

/-- A measurable event determined by the first n coordinates. -/
structure PastEvent (A : Set (ℕ → I)) (n : ℕ) : Prop where
  measurable : MeasurableSet A
  fixed : ∀ u v, (∀ i < n, u i = v i) → (u ∈ A ↔ v ∈ A)

theorem PastEvent.inter (h : PastEvent A n) (g : PastEvent B n) : PastEvent (A ∩ B) n :=
  ⟨h.measurable.inter g.measurable, fun u v eq => and_congr (h.fixed u v eq) (g.fixed u v eq)⟩

theorem PastEvent.wider (h : PastEvent A n) {m : ℕ} (le : n ≤ m) : PastEvent A m :=
  ⟨h.measurable, fun u v eq => h.fixed u v (fun i hi => eq i (hi.trans_le le))⟩

theorem peel (p : Measure I) [IsProbabilityMeasure p] (h : MeasurableSet A) :
    iid p A = ∫⁻ i, iid p {u | prepend i u ∈ A} ∂p := by
  calc
    _ = ((p.prod (iid p)).map (fun a => prepend a.1 a.2)) A :=
      congrArg (fun μ : Measure (ℕ → I) => μ A) (iid_prepend p).symm
    _ = _ := by
      rw [Measure.map_apply measurable_prepend h, Measure.prod_apply (measurable_prepend h)]
      rfl

theorem fresh (p : Measure I) [IsProbabilityMeasure p] (h : PastEvent A n)
    (b : MeasurableSet B) :
    iid p (A ∩ rest n ⁻¹' B) = iid p A * iid p B := by
  induction n generalizing A with
  | zero =>
    by_cases ne : A.Nonempty
    · obtain ⟨u,hu⟩ := ne
      have eq : A = Set.univ := Set.eq_univ_of_forall fun v =>
        (h.fixed u v (by simp)).mp hu
      rw [eq,Set.univ_inter,measure_univ,one_mul]
      rfl
    · simp [Set.not_nonempty_iff_eq_empty.mp ne]
  | succ n ih =>
    rw [peel p (h.measurable.inter ((measurable_rest _) b)),peel p h.measurable]
    rw [← lintegral_mul_const' _ _ (measure_ne_top (iid p) B)]
    apply lintegral_congr
    intro i
    have past : PastEvent {u | prepend i u ∈ A} n := by
      constructor
      · exact (measurable_prepend.comp (measurable_prodMk_left (x := i))) h.measurable
      · intro u v eq
        apply h.fixed
        rintro (_|k) hk
        · rfl
        · exact eq k (Nat.lt_of_succ_lt_succ hk)
    exact ih past

theorem fresh_map (p : Measure I) [IsProbabilityMeasure p] (h : PastEvent A n) :
    ((iid p).restrict A).map (rest n) = iid p A • iid p := by
  ext B b
  rw [Measure.map_apply (measurable_rest _) b,Measure.restrict_apply ((measurable_rest _) b),
    Set.inter_comm,fresh p h b,Measure.smul_apply,smul_eq_mul]

theorem fresh_integral (p : Measure I) [IsProbabilityMeasure p] (h : PastEvent A n)
    {f : I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in A, f (u n) ∂iid p) = iid p A * ∫⁻ i, f i ∂p := by
  have meas : Measurable (fun u : ℕ → I => f (u 0)) := hf.comp (measurable_pi_apply _)
  have eq := lintegral_map (μ := (iid p).restrict A) meas (measurable_rest n)
  rw [fresh_map p h,lintegral_smul_measure,smul_eq_mul] at eq
  simp only [rest,zero_add] at eq
  rw [← eq]
  exact congrArg (iid p A * ·) ((measurePreserving_eval_infinitePi
    (fun _ : ℕ => p) 0).lintegral_comp hf)

end FlagRecovery.Barrier.Passage.Sharp
end
