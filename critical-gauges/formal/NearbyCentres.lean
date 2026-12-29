import NearbyPolynomial

/-! All centres at once. The constants are independent even of
the nonsingular affine coordinate change preceding the reading. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree
variable {P : Set Params}

theorem squared_distance (v : Point) (A : End) (b : Point) :
    (fun x => ((distance v ∘ affineMap A b) x)^2) = square v ∘ affineMap A b :=
  funext (fun _ => recover _ _)

theorem Patch.centres (h : Patch P) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ z ∈ P, ∀ k : Small z, ∀ p : ℝ, ∀ a : Range p, 1/8 ≤ p →
    ∀ A : End, Function.Surjective A → ∀ b v : Point,
      UniformLaw k.limitSet (source k a) c M β (distance v ∘ affineMap A b) := by
  have n : 0 < (2:ℕ) := by decide
  obtain ⟨J,d,pj,pd,du,test⟩ := h.families n (le_refl (0:ℝ))
  obtain ⟨c,M,β,p₁,p₂,p₃,bnd⟩ := boundary pj (show 0 < d/4 by positivity)
    (by linarith only [du])
  refine ⟨c,M,β,p₁,p₂,p₃,?_⟩
  intro z hz k p a lo A hA b v
  have ctrl := poly_control k b hA (degree_square v) (analytic_square v) (square_nonconstant v)
  have sm : ContDiff ℝ ∞ (square v ∘ affineMap A b) := (degree_affine A b (degree_square v)).smooth
  have t := test z hz k _ sm ctrl
  have wide := h.wide hz k n (le_refl (0:ℝ)) sm ctrl
  rw [← squared_distance] at t wide
  have lip := (distance_lip v).comp (map_lipschitz A b)
  have pos : 0 < diam ((distance v ∘ affineMap A b) '' k.limitSet) := by
    apply Metric.diam_pos _ (k.compact.image lip.continuous).isBounded
    obtain ⟨x,hx,y,hy,e⟩ := width_of_diam k
      (g := fun x => ((distance v ∘ affineMap A b) x)^2)
      (lip.continuous.pow 2) (le_refl _)
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    intro eq
    dsimp only at e
    rw [eq,sub_self,abs_zero] at e
    exact (not_le.mpr wide) e
  refine bnd z k p a lo _ lip.continuous pos ?_
    (sqrt_family k lip.continuous (fun _ => Real.sqrt_nonneg _) t pd)
  let L := (↑((3:NNReal)*‖A‖₊) : ℝ)
  have l : 0 ≤ L := NNReal.coe_nonneg _
  exact ⟨L+1,by positivity,fun x _ y _ => (lip.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩

end Critical.Cantor.Near
end
