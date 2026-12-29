import TracePrice
import MarkedGauge

/-! Passing the coordinate estimates to all linear prices. The trace
test uses only the sum and mean of their coefficients. -/
noncomputable section
open Filter Topology InnerProductSpace Set
open FlagRecovery.Barrier.Passage
namespace Critical.Selected
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup U] [Module ℝ U] {d : ℕ}

def priceForm (q : Fin d) (θ : ℝ) (u : Fin d → U) (σ : Equiv.Perm (Fin d)) :=
  ∑ i, weight q θ i • u (σ i)

theorem eval_price (q : Fin d) (θ : ℝ) (u : Fin d → U) (σ : Equiv.Perm (Fin d))
    (m : U →ₗ[ℝ] ℝ) :
    m (priceForm q θ u σ) = pay q θ (m ∘ u) σ := by
  simp [priceForm,pay]

def centeredPrice (L : U →ₗ[ℝ] V) (info : V) : U →ᵃ[ℝ] V where
  toFun x := L x - info
  linear := L
  map_vadd' x y := by simp [sub_eq_add_neg,add_assoc]

theorem regular_prices (q : Fin d) (θ : ℝ)
    (u : Fin d → U) (mean total : U →ₗ[ℝ] ℝ) (tr : U) (L : U →ₗ[ℝ] V)
    (info : V) {h b : ℝ} (fixed : ∀ i, total (u i) = b)
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * b * mean tr) :
    0 ∉ convexHull ℝ ((centeredPrice L info ∘ priceForm q θ u) ''
      {σ ∈ univ | pay q θ (mean ∘ u) σ = h}) := by
  apply trace_exclusion _ _ mean total tr _ (fun σ => eval_price q θ u σ mean) different
  · intro x hx
    exact rigid x (sub_eq_zero.mp hx)
  · intro σ
    rw [eval_price,level,Finset.sum_mul]
    simp [pay,fixed]

theorem price_error (q : Fin d) (θ : ℝ) (u : Fin d → U)
    (L : U →ₗ[ℝ] V) (info : V) (a : Fin d → ℝ) (h : ℝ)
    (v : ℕ → Fin d → ℝ) (s : ℕ → ℝ) (S : ℕ → V →ₗ[ℝ] ℝ)
    (coord : ∀ i, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |v n i - n * a i - S n (L (u i))| ≤ B)
    (signal : ∀ᶠ n : ℕ in atTop, s n - n * h = S n info)
    (σ : Equiv.Perm (Fin d)) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |pay q θ (v n) σ - s n - n * (pay q θ a σ - h) -
       S n (centeredPrice L info (priceForm q θ u σ))| ≤ B := by
  choose B bound using coord
  refine ⟨∑ i, |weight q θ i| * B (σ i), ?_⟩
  filter_upwards [eventually_all.mpr bound,signal] with n hn eq
  have ident : pay q θ (v n) σ - s n - n * (pay q θ a σ - h) -
      S n (centeredPrice L info (priceForm q θ u σ)) =
      ∑ i, weight q θ i * (v n (σ i) - n * a (σ i) - S n (L (u (σ i)))) := by
    change _ - S n (L (priceForm q θ u σ) - info) = _
    simp only [priceForm,pay,map_sub,map_sum,map_smul,smul_eq_mul,← eq,
      mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    simp_rw [mul_left_comm (weight q θ _) (n : ℝ)]
    ring
  rw [ident]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hn (σ i)) (abs_nonneg _)

end Critical.Selected
