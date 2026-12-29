import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A deterministic form of the tied-cost argument. For a prescribed error we
choose the scalar tests before seeing the sequence of linear functionals.
No simultaneous limit over uncountably many evaluations is required.
-/
noncomputable section
namespace Critical.Costs
open InnerProductSpace Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {v y : E} {ε t : ℝ}

theorem minimize (fin : S.Finite) (ne : S.Nonempty) (miss : 0 ∉ convexHull ℝ S) :
    ∃ v ∈ convexHull ℝ S, 0 < ‖v‖ ∧
      (∀ z ∈ convexHull ℝ S, ‖v‖ ≤ ‖z‖) ∧ ∀ y ∈ S, ‖v‖^2 ≤ ⟪v,y⟫_ℝ := by
  have nh := ne.mono (subset_convexHull ℝ S)
  have c := convex_convexHull ℝ S
  obtain ⟨v,hv,h⟩ := exists_norm_eq_iInf_of_complete_convex nh
    (fin.isCompact_convexHull ℝ).isComplete c 0
  refine ⟨v,hv,norm_pos_iff.mpr (fun e => miss (e ▸ hv)),?_,?_⟩
  · intro z hz
    have d : ‖(0:E)-v‖ ≤ ‖(0:E)-z‖ := by
      rw [h]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : convexHull ℝ S)
    simpa using d
  · intro z hz
    have d := (norm_eq_iInf_iff_real_inner_le_zero c hv).mp h z
      (subset_convexHull ℝ S hz)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at d
    linarith

theorem direction (p : 0 < ‖v‖) (he : 0 < ε)
    (close : ‖v‖^2 ≤ ⟪v,y⟫_ℝ) (ht : 0 < t) (small : t ≤ 1/2)
    (room : t * ‖y‖^2 < ‖v‖ * ε) :
    ‖v - t • y‖ < ‖v‖ - t*(‖v‖-ε/2) := by
  have a : 0 < ‖v‖-t*(‖v‖-ε/2) := by
    nlinarith [mul_le_mul_of_nonneg_right small p.le, mul_pos ht he]
  have b : ‖v - t • y‖^2 < (‖v‖ - t*(‖v‖-ε/2))^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    nlinarith only [mul_lt_mul_of_pos_left room ht, mul_le_mul_of_nonneg_left close ht.le,
      sq_nonneg (t*(‖v‖-ε/2))]
  exact lt_of_pow_lt_pow_left₀ 2 a.le b

theorem scalar_tests (fin : S.Finite) (ne : S.Nonempty)
    (hv : v ∈ convexHull ℝ S) (p : 0 < ‖v‖) (close : ∀ y ∈ S, ‖v‖^2 ≤ ⟪v,y⟫_ℝ)
    (he : 0 < ε) :
    ∃ T : Set E, T.Finite ∧ ∃ η : ℝ, 0 < η ∧
      ∀ L : E →ₗ[ℝ] ℝ, (∀ z ∈ T, L z ≤ ‖z‖ + η) →
        (∃ y ∈ S, L y < ‖v‖ + ε) ∧
        (‖v‖-η ≤ L v → ∀ y ∈ S, ‖v‖-ε < L y) := by
  obtain ⟨x,_,maxi⟩ := fin.isCompact.exists_isMaxOn ne
    (show ContinuousOn (fun x => ‖x‖^2) S from (continuous_norm.pow 2).continuousOn)
  let t : ℝ := min (1/2) (‖v‖*ε/(‖x‖^2+1))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have sm : t ≤ 1/2 := min_le_left _ _
  have sz : t * (‖x‖^2+1) ≤ ‖v‖*ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨insert v ((fun y => v - t • y) '' S),
    (fin.image _).insert _,t*ε/8,by positivity,?_⟩
  intro L h
  constructor
  · by_contra! u
    have incl : S ⊆ {w | ‖v‖ + ε ≤ L w} := fun y hy => u y hy
    have e : ‖v‖+ε ≤ L v :=
      convexHull_min incl (convex_halfSpace_ge L.isLinear _) hv
    have b := h v (Set.mem_insert _ _)
    nlinarith [mul_le_mul_of_nonneg_right sm he.le]
  · intro near y hy
    have a : ‖y‖^2 ≤ ‖x‖^2 := maxi hy
    have b : t * ‖y‖^2 < ‖v‖ * ε := by
      nlinarith [mul_le_mul_of_nonneg_left a ht.le]
    have bound := direction p he (close y hy) ht sm b
    have test := h (v - t • y) (Set.mem_insert_of_mem _ ⟨y,hy,rfl⟩)
    rw [map_sub,map_smul,smul_eq_mul] at test
    apply lt_of_mul_lt_mul_left _ ht.le
    nlinarith [mul_pos ht he]

/-- The lower envelope has the optimal limsup. The upper tests are finite
for each specified error and the scalar lower test uses only the minimizer. -/
theorem fluctuation (fin : S.Finite) (ne : S.Nonempty) (miss : 0 ∉ convexHull ℝ S) :
    ∃ v ∈ convexHull ℝ S, 0 < ‖v‖ ∧ (∀ z ∈ convexHull ℝ S, ‖v‖ ≤ ‖z‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : Set E, T.Finite ∧ ∀ A : ℕ → E →ₗ[ℝ] ℝ,
        (∀ z ∈ T, ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, A n z ≤ ‖z‖ + d) →
        (∀ d : ℝ, 0 < d → ∃ᶠ n in atTop, ‖v‖-d ≤ A n v) →
        (∀ᶠ n in atTop, ∃ y ∈ S, A n y < ‖v‖ + ε) ∧
        (∃ᶠ n in atTop, ∀ y ∈ S, ‖v‖-ε < A n y) := by
  obtain ⟨v,hv,p,least,close⟩ := minimize fin ne miss
  refine ⟨v,hv,p,least,?_⟩
  intro ε he
  obtain ⟨T,f,η,hη,r⟩ := scalar_tests fin ne hv p close he
  refine ⟨T,f,?_⟩
  intro A upper peak
  have ev : ∀ᶠ n in atTop, ∀ z ∈ T, A n z ≤ ‖z‖ + η :=
    f.eventually_all.mpr fun z hz => upper z hz η hη
  exact ⟨ev.mono fun n hn => (r (A n) hn).1,
    ((peak η hη).and_eventually ev).mono fun n hn => (r (A n) hn.2).2 hn.1⟩

end Critical.Costs
