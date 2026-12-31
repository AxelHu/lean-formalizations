module

public import CommutingLifts.LieVerticesMapLiftScalars

/-!
# Coordinate changes, products and the integral scalar line
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {A B V W K : Type} [AddCommGroup A] [AddCommGroup B] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : A →ₗ[ℤ] V} {g : B →ₗ[ℤ] W}

theorem finite (hf : Extension K f) [Free ℤ A] [Module.Finite ℤ A] : Module.Finite K V :=
  Module.Finite.of_basis (basis hf (Free.chooseBasis ℤ A))

theorem transport (hf : Extension K f) (e : A ≃ₗ[ℤ] B) (d : V ≃ₗ[K] W)
    (h : ∀ x, g (e x) = d (f x)) : Extension K g where
  spans := by
    intro y hy
    clear hy
    obtain ⟨v,rfl⟩ := d.surjective y
    have hv := hf.spans (show v ∈ (⊤ : Submodule K V) from mem_top)
    induction hv using span_induction with
    | mem z hz =>
      obtain ⟨x,rfl⟩ := hz
      exact subset_span ⟨e x,h x⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact smul_mem _ r hx
  size := e.finrank_eq.symm.trans (hf.size.trans d.finrank_eq)

theorem prod [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    (hf : Extension K f) (hg : Extension K g) : Extension K (f.prodMap g) := by
  let a := Free.chooseBasis ℤ A
  let b := Free.chooseBasis ℤ B
  refine of_basis (a.prod b) ((basis hf a).prod (basis hg b)) ?_
  rintro (i|j)
  · simp [Basis.prod_apply]
  · simp [Basis.prod_apply]

def scalar (K : Type) [Field K] : ℤ →ₗ[ℤ] K :=
  (Int.castRingHom K).toAddMonoidHom.toIntLinearMap

theorem scalar_extension (K : Type) [Field K] : Extension K (scalar K) := by
  refine of_basis (Basis.singleton Unit ℤ) (Basis.singleton Unit K) ?_
  intro i
  rw [Basis.singleton_apply,Basis.singleton_apply]
  exact Int.cast_one

end
end CommutingLifts.LieVertices.MapLift
