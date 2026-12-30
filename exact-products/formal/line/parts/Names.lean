omit [Nonempty A] in
/-- Only the names of letters need a finite mean spelling.
Their maps and ratios need not factor over those digits. -/
lemma binary_names (p : Law A) (pos : ∀ i, p.μ {x | x 0 = i} ≠ 0)
    (ent : FiniteCost p.μ (letter A)) :
    ∃ f : A → List (Fin 2), Function.Injective f ∧ (∀ i, 0 < (f i).length) ∧
      Integrable (fun x ↦ ((f (x 0)).length : ℝ)) p.μ := by
  let P := mass p.μ (letter A)
  have totalP : HasSum P 1 := total p.μ (letter A)
  have hP (i : A) : 0 < P i := ENNReal.toReal_pos (pos i) (measure_ne_top _ _)
  let d := fun i ↦ ⌈bits (P i)⌉₊ + 1
  have low (n : ℕ) (i : A) (e : d i = n) : ((2:ℝ)^n)⁻¹ ≤ P i := by
    apply (Real.log_le_log_iff (by positivity) (hP i)).mp
    rw [Real.log_inv, Real.log_pow, neg_le]
    apply (div_le_iff₀ log_two_pos).mp
    change bits (P i) ≤ (n:ℝ)
    rw [← e]
    exact (Nat.le_ceil _).trans (by unfold d; push_cast; linarith)
  have bound (n : ℕ) : Nonempty ({i : A // d i = n} ↪ (Fin n → Fin 2)) := by
    let s := {i : A | d i = n}
    have small : ∀ᶠ i in cofinite, P i < ((2:ℝ)^n)⁻¹ :=
      totalP.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
    have hs : s.Finite := by
      refine (show {i | ¬ P i < ((2:ℝ)^n)⁻¹}.Finite from small).subset ?_
      intro i hi
      exact (low n i hi).not_gt
    letI := hs.fintype
    change Nonempty (s ↪ (Fin n → Fin 2))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    let S := hs.toFinset
    have le : ∑ i ∈ S, P i ≤ 1 :=
      (totalP.summable.sum_le_tsum S (fun i _ ↦ (hP i).le)).trans_eq totalP.tsum_eq
    have k := (Finset.sum_le_sum (s := S)
      (fun i hi ↦ low n i (hs.mem_toFinset.mp hi))).trans le
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      one_mul] at k
    have card : S.card = Fintype.card s := Set.Finite.card_toFinset hs
    rw [card] at k
    exact_mod_cast k
  let T (n : ℕ) (i : {x : A // d x = n}) := List.ofFn ((bound n).some i)
  have len (n : ℕ) (i : {x : A // d x = n}) : (T n i).length = n := List.length_ofFn
  have inj {n m : ℕ} {i : {x : A // d x = n}} {j : {x : A // d x = m}}
      (e : T n i = T m j) : i.val = j.val := by
    have same := congrArg List.length e
    rw [len, len] at same
    subst m
    exact congrArg Subtype.val ((bound n).some.injective (List.ofFn_injective e))
  let f := fun i ↦ T (d i) ⟨i,rfl⟩
  have length (i : A) : (f i).length = d i := len _ _
  refine ⟨f, fun i j h ↦ inj h, fun i ↦ by rw [length]; exact Nat.succ_pos _, ?_⟩
  have m := ((letter A).measurable (fun i ↦ ((f i).length : ℝ))).aestronglyMeasurable
    (μ := p.μ)
  apply (Integrable.add (show Integrable (info p.μ (letter A)) p.μ from ent)
    (integrable_const (2:ℝ))).mono' m
  refine ae_of_all _ fun x ↦ ?_
  change ‖((f (x 0)).length : ℝ)‖ ≤ bits (P (x 0)) + 2
  rw [length,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  unfold d
  push_cast
  linarith [Nat.ceil_lt_add_one (bits_nn p.μ (letter A) (x 0))]
