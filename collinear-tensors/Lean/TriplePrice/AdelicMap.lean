module
public import TriplePrice.GradeVolumes
public import TriplePrice.UnitCorner

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open Corner
open scoped Classical

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Data of orthogonalization at one place. The two triangular orders
are independent. The bound is for arbitrary exterior coordinates. -/
structure Local (R : Type*) [Field R] (a b : J → ℝ) where
  v : R → ℝ
  unit : v 1 = 0
  f : J → ℝ
  g : J → ℝ
  s : J → ℝ
  sorted : Monotone s
  U : Matrix J J R
  B : Matrix J J R
  source : UnitChange a U
  target : UnitChange b B
  exterior : MinorTest v (B * U) s f g

/-- First choose the basis and the global list from the rational map.
All local orthogonalization and spectral data are supplied afterwards. -/
theorem comparison (D : Degree K X) (E : Degree K Y)
    (p : X →ₗ[K] W) (hp : Function.Surjective p) (i : W →ₗ[K] Y) (hi : Function.Injective i) :
    ∃ (B : Basis (Fin (finrank K W)) K W) (a b : Fin (finrank K W) → ℝ),
      (D.projection p hp).Splits B a ∧ (E.intersection i hi).Splits B b ∧
      Monotone (fun j => b j - a j) ∧
      ∀ {V : Type*} [Fintype V] {R : V → Type*} [∀ v, Field (R v)]
        (w : V → ℝ) (_ : ∀ v, 0 ≤ w v) (L : ∀ v, Local (R v) a b),
        Volumes (D.quotient p) B a b (mean w (fun v => (L v).f)) →
        Volumes (E.induced i) B b a (mean w (fun v => (L v).g)) →
        ∀ k, Pin.initialSum (mean w (fun v => (L v).s)) k ≤
          Pin.initialSum (fun j => b j - a j) k := by
  obtain ⟨B, a, b, hA, hB, hm⟩ := (D.projection p hp).sorted (E.intersection i hi)
  refine ⟨B, a, b, hA, hB, hm, ?_⟩
  intro V _ R _ w hw L hU hV k
  exact adelic_prefixes w _ (fun v => (L v).f) (fun v => (L v).g) a b hw
    (fun v => (L v).sorted)
    (fun v => local_cut _ (L v).unit _ _ _ _ _ hm _ _ (L v).source (L v).target (L v).exterior)
    (source_volume D p hp hA hU) (target_volume E i hi hB hV) k

end TriplePrice.Flags
