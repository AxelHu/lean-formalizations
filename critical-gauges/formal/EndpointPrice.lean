import LinearPrices

/-! At full dimension the mean comparison is an equality. A trace
relation must then have precisely the prescribed total coefficient. -/
noncomputable section
open Set
namespace Critical.Selected
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup U] [Module ℝ U] {d : ℕ}

theorem endpoint_prices (q : Fin d) (θ : ℝ) (u : Fin d → U)
    (mean total : U →ₗ[ℝ] ℝ) (tr : U) (L : U →ₗ[ℝ] V)
    (info : V) {h b : ℝ} (fixed : ∀ i, total (u i) = b)
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * b * mean tr ∨
      ∀ t : ℝ, t * total tr = level q θ * b → L (t • tr) ≠ info) :
    0 ∉ convexHull ℝ ((centeredPrice L info ∘ priceForm q θ u) ''
      {σ ∈ univ | pay q θ (mean ∘ u) σ = h}) := by
  rcases different with a|a
  · exact regular_prices q θ u mean total tr L info fixed rigid a
  rw [image_comp,← AffineMap.image_convexHull]
  rintro ⟨x,hx,eq⟩
  have e : L x = info := sub_eq_zero.mp eq
  have bnd : total x = level q θ * b := by
    apply Ties.face_eq (s := univ)
    apply convexHull_mono _ hx
    rintro _ ⟨σ,_,rfl⟩
    refine ⟨mem_univ _,?_⟩
    rw [eval_price,level,Finset.sum_mul]
    simp [pay,fixed]
  obtain ⟨t,rfl⟩ := rigid x e
  rw [map_smul,smul_eq_mul] at bnd
  exact a t bnd e

end Critical.Selected
