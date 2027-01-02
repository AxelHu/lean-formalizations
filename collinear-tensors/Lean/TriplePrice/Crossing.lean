module
public import TriplePrice.Reduction

/-!
# Passing an integral inverse through reduction

For a constraint f x = D y on a free set of y variables, the projection
on the reduced y variables keeps at least the old rank of f x modulo the
maximal ideal. This works even when D reduces to zero or is singular.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module
open scoped Classical
variable {R k M I J : Type*} [CommRing R] [Field k]
    (σ : R →+* k) [RingHomSurjective σ] [AddCommGroup M] [Module R M]

/-- Coordinatewise reduction. -/
def reduceVec (I : Type*) : (I → R) →ₛₗ[σ] (I → k) where
  toFun x i := σ (x i)
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

theorem reduceVec_surjective (I : Type*) :
    Function.Surjective (reduceVec σ I) := by
  intro x
  choose y hy using fun i => RingHomSurjective.is_surjective (σ := σ) (x i)
  exact ⟨y, funext hy⟩

/-- Multiplication by a vector on a free module. -/
def diagonalLin {A : Type*} [CommRing A] (d : J → A) : (J → A) →ₗ[A] (J → A) where
  toFun x i := d i * x i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

variable [PreValuationRing R] [Fintype J]

/-- Allow y to vary freely and impose all coordinates of f x = D y.
A solution contributes its reduction to W. -/
theorem crossing_linear (U : Submodule R M)
    (f : M →ₗ[R] (J → R)) (D : (J → R) →ₗ[R] (J → R))
    (D' : (J → k) →ₗ[k] (J → k))
    (hD : ∀ y, reduceVec σ J (D y) = D' (reduceVec σ J y))
    (W : Submodule k (J → k))
    (hW : ∀ x ∈ U, ∀ y, f x = D y → reduceVec σ J y ∈ W) :
    finrank k ((U.map f).map (reduceVec σ J)) ≤ finrank k W := by
  let p := reduceVec σ J
  let V := (U.map f).map p
  let Q := U.prod (⊤ : Submodule R (J → R))
  let π : M × (J → R) →ₛₗ[σ] (J → k) × (J → k) :=
    { toFun := fun xy => (p (f xy.1), p xy.2)
      map_add' := by intro x y; simp
      map_smul' := by intro a x; simp [LinearMap.map_smulₛₗ] }
  let g : M × (J → R) →ₗ[R] (J → R) :=
    f.comp (LinearMap.fst _ _ _) - D.comp (LinearMap.snd _ _ _)
  have hstart : V.prod (⊤ : Submodule k (J → k)) ≤ Q.map π := by
    rintro ⟨u, v⟩ h
    obtain ⟨_, ⟨x, hx, rfl⟩, hu⟩ := h.1
    obtain ⟨y, hy⟩ := reduceVec_surjective σ J v
    exact ⟨(x, y), ⟨hx, Submodule.mem_top⟩, Prod.ext hu hy⟩
  let graph := D'.prod (LinearMap.id (R := k) (M := J → k))
  have hend : (Q ⊓ LinearMap.ker g).map π ≤ W.map graph := by
    rintro _ ⟨⟨x,y⟩, ⟨hq,hg⟩, rfl⟩
    change f x - D y = 0 at hg
    have he := sub_eq_zero.mp hg
    refine ⟨p y, hW x hq.1 y he, ?_⟩
    apply Prod.ext
    · change D' (p y) = p (f x)
      rw [he]
      exact (hD y).symm
    · rfl
  have h1 := Submodule.finrank_mono hstart
  rw [(V.prodEquiv (⊤ : Submodule k (J → k))).finrank_eq, Module.finrank_prod,
    finrank_top, Module.finrank_pi] at h1
  have h2 := reduction_ker π Q g
  have h3 := (Submodule.finrank_mono hend).trans (W.finrank_map_le graph)
  change finrank k V ≤ finrank k W
  omega

/-- An arbitrary integral inverse diagonal on a prefix of coordinates. -/
theorem crossing_diagonal (U : Submodule R M) (f : M →ₗ[R] (J → R)) (d : J → R)
    (W : Submodule k (J → k))
    (hW : ∀ x ∈ U, ∀ y : J → R, (∀ i, f x i = d i * y i) → reduceVec σ J y ∈ W) :
    finrank k ((U.map f).map (reduceVec σ J)) ≤ finrank k W :=
  crossing_linear σ U f (diagonalLin d) (diagonalLin (reduceVec σ J d))
    (fun y => funext fun i => map_mul σ (d i) (y i)) W
    (fun x hx y he => hW x hx y (fun i => congrFun he i))

end TriplePrice
