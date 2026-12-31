module
public import CommutingLifts.LieVerticesOrbitRankLevel
public import CommutingLifts.LieVerticesOrbitRankLift

/-!
# Lifting from a common pattern of signs on the cyclic characters.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms MapLift Cancellation
namespace OrbitRank

variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)

variable {X Y : Type} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Fintype G] (gp : IsPGroup p G)
    {a : Box.System G (ZMod p) X} {b : Box.System G (ZMod p) Y}
    {c : Box.System G ℚ X} {d : Box.System G ℚ Y}
    {s : Subgroup G → ℤ} {n : ℤ}



omit [Fintype G] in
theorem prod_trace [FiniteDimensional ℚ Aq] [FiniteDimensional ℚ Bq] (g : G) :
    LinearMap.trace ℚ _ ((ρq.prod σq) g) =
      LinearMap.trace ℚ _ (ρq g) + LinearMap.trace ℚ _ (σq g) :=
  LinearMap.congr_fun (LinearMap.trace_prodMap ℚ Aq Bq) (ρq g,σq g)

include haq hbq hap hbp gp in
theorem signed_lift (ha : Affords a ρp) (hb : Affords b σp)
    (h : ∀ P, a.At P (s P) ∧ b.At P (s P))
    (r : Subgroup G → ℤ)
    (ta : ∀ g : G, LinearMap.trace ℚ _ (ρq g) =
      (-1 : ℚ)^(r (Subgroup.zpowers g)) * level a (Subgroup.zpowers g))
    (tb : ∀ g : G, LinearMap.trace ℚ _ (σq g) =
      (-1 : ℚ)^(r (Subgroup.zpowers g)) * level b (Subgroup.zpowers g))
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ v : A →ₗ[ℤ] B, v ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (v x) := by
  let : FiniteDimensional ℚ Aq := MapLift.finite haq.toExtension
  let : FiniteDimensional ℚ Bq := MapLift.finite hbq.toExtension
  apply block haq hbq hap hbp _ u hu
  apply balance _ gp (ha.direct hb).models (s := s)
    (fun P => a.at_sum b (gp.to_subgroup P) (h P).1 (h P).2)
  intro g
  let P := Subgroup.zpowers g
  rw [prod_trace, prod_trace, ta, tb, ta, tb, Subgroup.zpowers_inv, ← sq,
    alt_sum, level_count (gp.to_subgroup P) (h P).1, level_count (gp.to_subgroup P) (h P).2,
    ← mul_add, ← mul_add, mul_pow, mul_pow, sign_square, sign_square]

end OrbitRank

end LieVertices

end
end CommutingLifts
