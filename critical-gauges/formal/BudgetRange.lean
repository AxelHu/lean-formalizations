import MarkedGauge
import Mathlib.Order.Interval.Finset.Fin

/-! Entropy can be spent in the interior or at the full endpoint. -/
noncomputable section
open Set
namespace Critical.Selected
variable {d : ℕ} {a : Fin d → ℝ} {h θ : ℝ} {q : Fin d}

theorem spend (q : Fin d) (θ : ℝ) (f : Fin d → ℝ) :
    (∑ i, weight q θ i * f i) = (∑ i ∈ Finset.Iio q, f i) + θ * f q := by
  have eq : Finset.Iio q = Finset.univ.filter (fun i => i < q) := by ext; simp
  rw [eq,Finset.sum_filter]
  have one : θ*f q = ∑ i, if i = q then θ*f i else 0 := by simp
  rw [one,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = q
  · simp [hi,weight]
  · simp [weight,hi,ite_mul]

theorem level_eq : level q θ = q.val + θ := by
  simpa [level,Fin.card_Iio] using spend q θ (fun _ => 1)

theorem sorted_bill (a : Fin d → ℝ) :
    criticalPrice q θ a =
      (∑ i ∈ Finset.Iio q, a (Tuple.sort a i)) + θ * lastSide q a := by
  let σ := Tuple.sort a
  let t := lastSide q a
  erw [← spend q θ (a ∘ σ)]
  have diff : level q θ * t - pay q θ a σ = ∑ i, weight q θ i * (t - a (σ i)) := by
    simp only [level,pay,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  have splitCost : excess a t = ∑ i, max 0 (t - a (σ i)) :=
    (Equiv.sum_comp σ fun i => max 0 (t-a i)).symm
  have eq : level q θ * t - pay q θ a σ = excess a t := by
    rw [diff,splitCost]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i q with h|rfl|h
    · have le : a (σ i) ≤ t := Tuple.monotone_sort a h.le
      rw [weight,if_pos h,one_mul,max_eq_right (sub_nonneg.mpr le)]
    · simp [t,lastSide,σ]
    · have le : t ≤ a (σ i) := Tuple.monotone_sort a h.le
      rw [weight,if_neg h.not_gt,if_neg h.ne',zero_mul,max_eq_left (sub_nonpos.mpr le)]
  change level q θ * t - excess a t = pay q θ a σ
  rw [← eq,sub_sub_cancel]

theorem budget_exists (pos : ∀ i, 0 < a i) (hp : 0 < h) (le : h ≤ ∑ i, a i) :
    ∃ (q : Fin d) (θ : ℝ), θ ∈ Ioc (0:ℝ) 1 ∧ criticalPrice q θ a = h := by
  classical
  let f := a ∘ Tuple.sort a
  let S := Finset.univ.filter fun q => h ≤ ∑ i ∈ Finset.Iic q, f i
  have un : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at le
    exact hp.not_ge le
  have ne : S.Nonempty := by
    let j := Finset.univ.max' un
    have eq : Finset.Iic j = Finset.univ := by
      exact Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr
        (Finset.le_max' _ _ (Finset.mem_univ i))
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [eq]
    exact le.trans_eq (Equiv.sum_comp (Tuple.sort a) a).symm
  let q := S.min' ne
  let b := ∑ i ∈ Finset.Iio q, f i
  have below : b < h := by
    by_cases before : (Finset.Iio q).Nonempty
    · let j := (Finset.Iio q).max' before
      have lt : j < q := Finset.mem_Iio.mp (Finset.max'_mem _ before)
      have eq : Finset.Iio q = Finset.Iic j := by
        ext i
        exact ⟨fun hi => Finset.mem_Iic.mpr (Finset.le_max' _ _ hi),
          fun hi => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hi) lt)⟩
      by_contra! hbn
      have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← eq];exact hbn⟩
      exact lt.not_ge (Finset.min'_le _ _ mem)
    · simpa only [b,Finset.not_nonempty_iff_eq_empty.mp before,Finset.sum_empty] using hp
  have up : h ≤ f q + b := by
    have eq : Finset.Iic q = insert q (Finset.Iio q) := by
      ext i
      simp [le_iff_eq_or_lt]
    have hit := (Finset.mem_filter.mp (Finset.min'_mem S ne)).2
    rw [eq,Finset.sum_insert (by simp)] at hit
    exact hit
  have den : 0 < f q := pos _
  refine ⟨q,(h-b)/f q,⟨div_pos (sub_pos.mpr below) den,
    (div_le_one den).mpr (sub_le_iff_le_add.mpr up)⟩,?_⟩
  rw [sorted_bill]
  change b + (h-b)/f q * f q = h
  rw [div_mul_cancel₀ _ den.ne',add_sub_cancel]

theorem endpoint (ht : θ ∈ Ioc (0:ℝ) 1) (a : Fin d → ℝ) :
    level q θ < d ∨ level q θ = d ∧ criticalPrice q θ a = ∑ i, a i := by
  by_cases lt : level q θ < d
  · exact .inl lt
  have h : (q.val:ℝ) + 1 ≤ d := by exact_mod_cast q.isLt
  have e : level q θ = d := le_antisymm (by rw [level_eq];linarith [ht.2]) (le_of_not_gt lt)
  refine .inr ⟨e,?_⟩
  have last : q.val+1 = d := by
    have eq : (q.val:ℝ)+1 = d := by rw [level_eq] at e;linarith [ht.2]
    exact_mod_cast eq
  have one : θ = 1 := by
    have cast : (q.val:ℝ) + 1 = d := by exact_mod_cast last
    rw [level_eq] at e
    linarith
  have all (i : Fin d) : weight q θ i = 1 := by
    have le : i ≤ q := by omega
    rcases le.eq_or_lt with rfl|l
    · simp [weight,one]
    · simp [weight,l]
  obtain ⟨σ,_,hs⟩ := (dual_identity q ht a).1
  change criticalPrice q θ a = _
  exact hs.symm.trans (by simp only [pay,all,one_mul];exact Equiv.sum_comp σ a)

theorem positive_choice {v b : ℝ} (hv : 0 < v) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c * Real.sqrt (v / Real.log 2) < b / Real.log 2 := by
  have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have den : 0 < Real.sqrt (v / Real.log 2) := by positivity
  obtain ⟨c,pc,hc⟩ := exists_between
    (by positivity : 0 < (b / Real.log 2) / Real.sqrt (v / Real.log 2))
  exact ⟨c,pc,(lt_div_iff₀ den).mp hc⟩

end Critical.Selected
