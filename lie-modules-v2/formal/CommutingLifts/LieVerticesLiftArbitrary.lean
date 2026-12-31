module
public import CommutingLifts.LieVerticesLiftForm
public import CommutingLifts.LieVerticesOrbitRankSigned

/-!
# Equivariant lifting over arbitrary local lattices with common graded permutation cells
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith MapLift Norms Cancellation OrbitRank
namespace Descent
attribute [local instance] MapLift.tower zp_charZero

variable {G A B : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup A] [Module (Zp p) A] [Free (Zp p) A] [Module.Finite (Zp p) A]
    [AddCommGroup B] [Module (Zp p) B] [Free (Zp p) B] [Module.Finite (Zp p) B]
    {ρ : Representation (Zp p) G A} {σ : Representation (Zp p) G B}
    {Ap Bp : Type} [AddCommGroup Ap] [AddCommGroup Bp]
    [Algebra (Zp p) (ZMod p)] [Module (Zp p) Ap] [Module (Zp p) Bp]
    [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    [IsScalarTower (Zp p) (ZMod p) Ap] [IsScalarTower (Zp p) (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    {ap : A →ₗ[Zp p] Ap} {bp : B →ₗ[Zp p] Bp}
    (hap : Fiber ρ ρp ap) (hbp : Fiber σ σp bp)

omit [Module.Finite (Zp p) A] [Module.Finite (Zp p) B] [Fintype G] in
theorem promote (u : Ap →ₗ[ZMod p] Bp)
    (v : lattice ρ →ₗ[ℤ] lattice σ) (hv : v ∈ hom (integral ρ) (integral σ))
    (h : ∀ x : lattice ρ, u (ap x.val) = bp (v x).val) :
    ∃ z : A →ₗ[Zp p] B, z ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (z x) := by
  refine ⟨_,lift_hom ρ hv,?_⟩
  have he : (u.restrictScalars (Zp p)).comp ap = bp.comp (liftMap ρ v) := by
    apply (NormChange.localized_base p (lattice ρ).subtype).algHom_ext
    intro x
    change u (ap x.val) = bp (liftMap ρ v x.val)
    rw [lift_at,h]
  exact LinearMap.congr_fun he

variable {Aq Bq : Type} [AddCommGroup Aq] [AddCommGroup Bq]
    [Algebra (Zp p) ℚ] [Module (Zp p) Aq] [Module (Zp p) Bq]
    [Module ℚ Aq] [Module ℚ Bq]
    [IsScalarTower (Zp p) ℚ Aq] [IsScalarTower (Zp p) ℚ Bq]
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[Zp p] Aq} {bq : B →ₗ[Zp p] Bq}
    (haq : Fiber ρ ρq aq) (hbq : Fiber σ σq bq)

include hap hbp haq hbq

theorem criterion (h : finrank (ZMod p) (hom ρp σp) ≤ finrank ℚ (hom ρq σq))
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ z : A →ₗ[Zp p] B, z ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (z x) := by
  obtain ⟨v,hv,he⟩ := MapLift.lift (haq.integer ρ) (hbq.integer σ)
    (hap.integer ρ) (hbp.integer σ) h u hu
  exact promote u v hv he

variable {X Y : Type} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (gp : IsPGroup p G)
    {a : Box.System G (ZMod p) X} {b : Box.System G (ZMod p) Y}
    {c : Box.System G ℚ X} {d : Box.System G ℚ Y}
    {s : Subgroup G → ℤ} {n : ℤ}

include gp

theorem cells (ha : Affords a ρp) (hb : Affords b σp)
    (h : ∀ P, a.At P (s P) ∧ b.At P (s P)) (hc : Affords c ρq) (hd : Affords d σq)
    (h1 : a.w = c.w) (h2 : b.w = d.w)
    (cc : Concentrated c.w c.d n) (cd : Concentrated d.w d.d n)
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ z : A →ₗ[Zp p] B, z ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (z x) := by
  obtain ⟨v,hv,he⟩ := lift_cells (haq.integer ρ) (hbq.integer σ)
    (hap.integer ρ) (hbp.integer σ) gp ha hb h hc hd h1 h2 cc cd u hu
  exact promote u v hv he

theorem signed (ha : Affords a ρp) (hb : Affords b σp)
    (h : ∀ P, a.At P (s P) ∧ b.At P (s P))
    (r : Subgroup G → ℤ)
    (ta : ∀ g : G, LinearMap.trace ℚ _ (ρq g) =
      (-1 : ℚ)^(r (Subgroup.zpowers g)) * level a (Subgroup.zpowers g))
    (tb : ∀ g : G, LinearMap.trace ℚ _ (σq g) =
      (-1 : ℚ)^(r (Subgroup.zpowers g)) * level b (Subgroup.zpowers g))
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ z : A →ₗ[Zp p] B, z ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (z x) := by
  obtain ⟨v,hv,he⟩ := signed_lift (haq.integer ρ) (hbq.integer σ)
    (hap.integer ρ) (hbp.integer σ) gp ha hb h r ta tb u hu
  exact promote u v hv he

end Descent

end LieVertices

end
end CommutingLifts
