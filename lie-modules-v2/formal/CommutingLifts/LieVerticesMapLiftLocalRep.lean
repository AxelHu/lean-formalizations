module

public import CommutingLifts.LieVerticesMapLiftLocalEquiv

/-!
# Localization of representations and a simultaneous lifting statement
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

section
variable {A Al : Type} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    [AddCommGroup Al] [Module (Zp p) Al] (i : A →ₗ[ℤ] Al)
    [IsLocalizedModule (primeIdeal p).primeCompl i]
variable {G : Type} [Group G] (ρ : Representation ℤ G A)

/-- The action of `G` on an arbitrary choice of localization. -/
def localRep : Representation (Zp p) G Al where
  toFun g := localMap (p := p) i i (ρ g)
  map_one' := by
    apply local_ext i i
    intro x
    rw [localMap_apply,map_one]
    rfl
  map_mul' g h := by
    apply local_ext i i
    intro x
    change localMap (p := p) i i (ρ (g*h)) (i x) =
      localMap (p := p) i i (ρ g) (localMap (p := p) i i (ρ h) (i x))
    rw [localMap_apply,map_mul,localMap_apply,localMap_apply]
    rfl

@[simp] theorem localRep_apply (g : G) (x : A) :
    localRep (p := p) i ρ g (i x) = i (ρ g x) :=
  localMap_apply (p := p) i i (ρ g) x

end

variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)
variable {Al Bl : Type} [AddCommGroup Al] [AddCommGroup Bl]
    [Module (Zp p) Al] [Module (Zp p) Bl]
    (i : A →ₗ[ℤ] Al) (j : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl i]
    [IsLocalizedModule (primeIdeal p).primeCompl j]
variable {ρl : Representation (Zp p) G Al} {σl : Representation (Zp p) G Bl}
    (hi : ∀ g x, i (ρ g x) = ρl g (i x)) (hj : ∀ g y, j (σ g y) = σl g (j y))

include haq hbq hap hbp hi hj in
/-- One integral intertwiner realizes the prescribed isomorphism over the residue field
and an equivariant isomorphism between the given local models. -/
theorem lift_iso (hd : finrank (ZMod p) (hom ρp σp) ≤ finrank ℚ (hom ρq σq))
    (u : Ap ≃ₗ[ZMod p] Bp) (hu : u.toLinearMap ∈ hom ρp σp) :
    ∃ (v : A →ₗ[ℤ] B) (e : Al ≃ₗ[Zp p] Bl), v ∈ hom ρ σ ∧
      (∀ x, u (ap x) = bp (v x)) ∧ e.toLinearMap ∈ hom ρl σl ∧ ∀ x, e (i x) = j (v x) := by
  obtain ⟨v,he,hv⟩ := lift haq hbq hap hbp hd u.toLinearMap hu
  exact ⟨v,localEquiv hap.toExtension hbp.toExtension u v hv i j,he,hv,
    localEquiv_hom hap.toExtension hbp.toExtension u v hv i j hi hj he,
    localEquiv_apply hap.toExtension hbp.toExtension u v hv i j⟩

end
end CommutingLifts.LieVertices.MapLift
