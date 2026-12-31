module

public import CommutingLifts.LieVerticesMapLiftLocalization

/-!
# Any lift of an invertible residue map gives a local equivalence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B Ap Bp : Type} [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Ap] [AddCommGroup Bp]
    [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (ha : Extension (ZMod p) ap) (hb : Extension (ZMod p) bp)
    (u : Ap ≃ₗ[ZMod p] Bp) (v : A →ₗ[ℤ] B) (hv : ∀ x, u (ap x) = bp (v x))

variable {Al Bl : Type} [AddCommGroup Al] [AddCommGroup Bl]
    [Module (Zp p) Al] [Module (Zp p) Bl]
    (i : A →ₗ[ℤ] Al) (j : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl i]
    [IsLocalizedModule (primeIdeal p).primeCompl j]

/-- Inverting only the integers prime to `p` suffices for every integral lift. -/
def localEquiv : Al ≃ₗ[Zp p] Bl :=
  LinearEquiv.ofBijective (localMap (p := p) i j v)
    ⟨IsLocalizedModule.map_injective _ i j v (regular ha hb u v hv).1,
      localMap_surjective i j v (regular ha hb u v hv).2⟩

@[simp] theorem localEquiv_apply (x : A) :
    localEquiv ha hb u v hv i j (i x) = j (v x) :=
  localMap_apply (p := p) i j v x

variable {G : Type} [Group G] {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
variable {ρl : Representation (Zp p) G Al} {σl : Representation (Zp p) G Bl}
    (hi : ∀ g x, i (ρ g x) = ρl g (i x)) (hj : ∀ g y, j (σ g y) = σl g (j y))

include hi hj in
omit [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B] in
theorem localMap_hom (h : v ∈ hom ρ σ) : localMap (p := p) i j v ∈ hom ρl σl := by
  intro g y
  have he : (localMap (p := p) i j v).comp (ρl g) =
      (σl g).comp (localMap (p := p) i j v) := by
    apply local_ext i j
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,←hi,localMap_apply,localMap_apply,h g x,hj]
  exact LinearMap.congr_fun he y

include hi hj in
theorem localEquiv_hom (h : v ∈ hom ρ σ) :
    (localEquiv ha hb u v hv i j).toLinearMap ∈ hom ρl σl :=
  localMap_hom v i j hi hj h

end
end CommutingLifts.LieVertices.MapLift
