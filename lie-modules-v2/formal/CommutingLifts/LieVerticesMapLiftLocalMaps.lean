module

public import CommutingLifts.LieVerticesMapLiftLocalChange

/-!
# The Hom lattice localizes by the same equivariant map
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B Al Bl : Type} [AddCommGroup A] [AddCommGroup B]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Al] [AddCommGroup Bl]
    [Module (Zp p) Al] [Module (Zp p) Bl]
    (i : A →ₗ[ℤ] Al) (j : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl i]
    [IsLocalizedModule (primeIdeal p).primeCompl j]

theorem local_maps [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] :
    IsLocalizedModule (primeIdeal p).primeCompl (localMap (p := p) i j) := by
  let a := Free.chooseBasis ℤ A
  let := local_pi (p := p) (fun _ : Free.ChooseBasisIndex ℤ A => j)
  apply local_transport (LinearMap.piMap fun _ : Free.ChooseBasisIndex ℤ A => j)
    _ (a.constr ℤ (M' := B)) ((localBasis (p := p) i a).constr (Zp p))
  intro u
  apply (localBasis (p := p) i a).ext
  intro k
  rw [Basis.constr_basis,localBasis_apply,localMap_apply,Basis.constr_basis]
  rfl

variable {G : Type} [Group G] {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
variable {ρl : Representation (Zp p) G Al} {σl : Representation (Zp p) G Bl}
    (hi : ∀ g x, i (ρ g x) = ρl g (i x)) (hj : ∀ g y, j (σ g y) = σl g (j y))

include hi hj in
theorem local_linHom (g : G) (u : A →ₗ[ℤ] B) :
    localMap (p := p) i j (ρ.linHom σ g u) =
      ρl.linHom σl g (localMap (p := p) i j u) := by
  apply local_ext i j
  intro x
  rw [localMap_apply,Representation.linHom_apply,Representation.linHom_apply]
  simp only [LinearMap.comp_apply,← hi,localMap_apply,hj]

end
end CommutingLifts.LieVertices.MapLift
