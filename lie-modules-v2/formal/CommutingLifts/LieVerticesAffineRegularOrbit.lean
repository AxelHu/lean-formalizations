module

public import CommutingLifts.LieVerticesAffineRegularAction

/-!
# Recognizing a regular orbit by its stabilizer coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

/-- A single functional and its translates give all coordinates independently. -/
def Reads {R G X : Type} [CommRing R] [AddCommMonoid X] [Module R X]
    (op : G → X ≃ₗ[R] X) : Prop :=
  ∃ χ : X →ₗ[R] R, Function.Bijective (fun u => fun g => χ (op g u))

section

variable {R X I G D : Type} [CommRing R] [AddCommMonoid X] [Module R X]
    {V : I → Type} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

theorem advance (op : G → X ≃ₗ[R] X) (q : X ≃ₗ[R] ∀ i, V i) (o : I)
    (res : D → V o ≃ₗ[R] V o) (hr : Reads res)
    (g : I × D → G) (hg : Function.Bijective g)
    (x : ∀ i, V i ≃ₗ[R] V o)
    (h : ∀ i d u, q (op (g (i,d)) u) o = res d (x i (q u i))) :
    Reads op := by
  obtain ⟨χ,hχ⟩ := hr
  let r : V o ≃ (D → R) := Equiv.ofBijective _ hχ
  let t := q.toEquiv.trans ((Equiv.piCongrRight fun i => (x i).toEquiv.trans r).trans
    (Equiv.curry I D R).symm)
  let w : (G → R) ≃ (I × D → R) := (Equiv.ofBijective g hg).arrowCongr (Equiv.refl R) |>.symm
  let τ : X →ₗ[R] R := χ.comp ((LinearMap.proj o).comp q.toLinearMap)
  let F := fun u => fun j => τ (op j u)
  refine ⟨τ,show Function.Bijective F from ?_⟩
  have he : F = w.symm ∘ t := by
    funext u
    apply w.injective
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    funext a
    obtain ⟨i,d⟩ := a
    exact congrArg χ (h i d u)
  rw [he]
  exact w.symm.bijective.comp t.bijective

end

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart.Action

variable [FiniteDimensional K W] {s : Chart K W V} (A : s.Action)

theorem move_mul (g d : V ≃ₗ[K] V) (x : Space K W) :
    (A.move (g*d)).e x = (A.move g).e ((A.move d).e x) := by
  change toDual ((ofDual x).map (A.lift (g*d)).toLinearMap) =
    toDual (((ofDual x).map (A.lift d).toLinearMap).map (A.lift g).toLinearMap)
  rw [map_mul,← Submodule.map_comp]
  rfl

theorem move_one (x : Space K W) : (A.move 1).e x = x := by
  change toDual ((ofDual x).map (A.lift 1).toLinearMap) = x
  rw [map_one,show (1 : W ≃ₗ[K] W).toLinearMap = LinearMap.id from rfl,Submodule.map_id]
  rfl

variable (R : Type) [CommRing R] [Fintype (Space K W)]

abbrev lin (g : V ≃ₗ[K] V) := (A.move g).readB R (A.middle g)
abbrev aff (g : V ≃ₗ[K] V) := (A.move g).pull R (A.high g) (A.base g)
abbrev op (g : V ≃ₗ[K] V) := (A.move g).transport R (A.high g) (A.middle g) (A.base g)

theorem lin_mul (g d : V ≃ₗ[K] V) (u : B R s.H) :
    A.lin R (g*d) u = A.lin R d (A.lin R g u) := by
  apply Subtype.ext
  funext a
  change u.val (a.map (A.move (g*d)).e) =
    u.val ((a.map (A.move d).e).map (A.move g).e)
  simp only [List.map_map,Function.comp_def,funext (A.move_mul g d)]

theorem aff_mul (g d : V ≃ₗ[K] V) (u : St R s.E s.Y) :
    A.aff R (g*d) u = A.aff R d (A.aff R g u) := by
  apply Subtype.ext
  funext a
  change u.val (a.map (A.move (g*d)).e) =
    u.val ((a.map (A.move d).e).map (A.move g).e)
  simp only [List.map_map,Function.comp_def,funext (A.move_mul g d)]

theorem op_mul (g d : V ≃ₗ[K] V) (u : Hom R s.E s.H s.Y) :
    A.op R (g*d) u = A.op R d (A.op R g u) := by
  apply LinearMap.ext
  intro v
  have h : (A.lin R (g*d)).symm v = (A.lin R g).symm ((A.lin R d).symm v) := by
    apply (A.lin R (g*d)).injective
    rw [LinearEquiv.apply_symm_apply,A.lin_mul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  change A.aff R (g*d) (u ((A.lin R (g*d)).symm v)) =
    A.aff R d (A.aff R g (u ((A.lin R g).symm ((A.lin R d).symm v))))
  rw [h,A.aff_mul]

theorem lin_one (u : B R s.H) : A.lin R 1 u = u := by
  apply Subtype.ext
  funext a
  change u.val (a.map (A.move 1).e) = u.val a
  rw [show ⇑(A.move 1).e = id from funext A.move_one,List.map_id]

theorem aff_one (u : St R s.E s.Y) : A.aff R 1 u = u := by
  apply Subtype.ext
  funext a
  change u.val (a.map (A.move 1).e) = u.val a
  rw [show ⇑(A.move 1).e = id from funext A.move_one,List.map_id]

theorem op_one (u : Hom R s.E s.H s.Y) : A.op R 1 u = u := by
  apply LinearMap.ext
  intro v
  change A.aff R 1 (u ((A.lin R 1).symm v)) = u v
  rw [A.aff_one,(A.lin R 1).symm_apply_eq.mpr (A.lin_one R v).symm]

end Chart.Action

end
end CommutingLifts.LieVertices.AffineRegular
