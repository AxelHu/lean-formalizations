import NearbyQuantitative

/-! Degree bounds, nonflatness and all-centre estimates persist
under arbitrary invertible affine changes of coordinates. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree
variable {P : Set Params} {N : ℕ} {g : Point → ℝ}

def affineMap (A : End) (b x : Point) := A x + b

theorem map_cont (A : End) (b : Point) : Continuous (affineMap A b) :=
  A.continuous.add continuous_const

theorem map_onto {A : End} (b : Point) (hA : Function.Surjective A) :
    Function.Surjective (affineMap A b) := by
  intro x
  obtain ⟨y,e⟩ := hA (x-b)
  exact ⟨y,by rw [affineMap,e,sub_add_cancel]⟩

theorem degree_square (v : Point) : Degree 2 (square v) := by
  have single (i : Fin 3) : Degree 2 (fun x : Point => (x i - v i)^2) := by
    have c1 : Degree 1 (fun x : Point => x i) := by
      simpa using (degree_const 1 0).coordinate i
    have a := ((c1.coordinate i).add ((c1.mono (by decide : 1 ≤ 2)).scale (-2*v i))).add
      (degree_const ((v i)^2) 2)
    convert a using 1
    ext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ((single 0).add (single 1)).add (single 2)

theorem analytic_square (v : Point) : AnalyticOnNhd ℝ (square v) univ := by
  intro x _
  have single (i : Fin 3) : AnalyticAt ℝ (fun u : Point => (u i - v i)^2) x := by
    have a : AnalyticAt ℝ (fun u : Point => u i) x :=
      (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt _
    exact (a.sub analyticAt_const).pow _
  exact ((single 0).add (single 1)).add (single 2)

theorem pulled_nonflat {A : End} (b : Point) (hA : Function.Surjective A)
    (ana : AnalyticOnNhd ℝ g univ) (nc : ∃ x y, g x ≠ g y) (x : Point) :
    NonflatAt (g ∘ affineMap A b) x := by
  have f : AnalyticOnNhd ℝ (g ∘ affineMap A b) univ := by
    intro y _
    exact (ana _ (mem_univ _)).comp ((A.analyticAt y).add analyticAt_const)
  obtain ⟨u,v,e⟩ := nc
  obtain ⟨i,rfl⟩ := map_onto b hA u
  obtain ⟨j,rfl⟩ := map_onto b hA v
  exact analytic_nonflat f isPreconnected_univ
    ⟨i,mem_univ _,j,mem_univ _,e⟩ (mem_univ x)

theorem poly_control (k : Small z) {A : End} (b : Point) (hA : Function.Surjective A)
    (d : Degree N g) (ana : AnalyticOnNhd ℝ g univ) (nc : ∃ x y, g x ≠ g y) :
    Controlled z N 0 (g ∘ affineMap A b) :=
  degree_controlled k (degree_affine A b d) (fun x _ => pulled_nonflat b hA ana nc x)

theorem map_lipschitz (A : End) (b : Point) : LipschitzWith ‖A‖₊ (affineMap A b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [affineMap,affineMap,dist_add_right]
  exact A.lipschitz.dist_le_mul _ _

theorem Patch.polynomials (h : Patch P) (N : ℕ) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ z ∈ P, ∀ k : Small z, ∀ p : ℝ, ∀ a : Range p, 1/8 ≤ p →
    ∀ A : End, Function.Surjective A → ∀ b : Point,
    ∀ F : Polynomial3, F.totalDegree ≤ N → (∃ x y, value F x ≠ value F y) →
      UniformLaw k.limitSet (source k a) c M β (value F ∘ affineMap A b) := by
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.uniform_law (Nat.zero_lt_succ N) (le_refl (0:ℝ))
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro z hz k p a lo A hA b F d nc
  have d' := bounded_degree (p := F) (d.trans (Nat.le_succ _))
  exact all z hz k p a lo _ (degree_affine A b d').smooth
    (poly_control k b hA d' (AnalyticOnNhd.eval_mvPolynomial F) nc)

end Critical.Cantor.Near
end
