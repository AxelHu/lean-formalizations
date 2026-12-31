module
public import CommutingLifts.LieVerticesOrbitRankBlock

/-!
# Lifting maps via a pair of graded permutation bases.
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

include haq hbq hap hbp gp

/-- There is no compatibility condition on the four differentials. -/
theorem lift_cells (ha : Affords a ρp) (hb : Affords b σp)
    (h : ∀ P, a.At P (s P) ∧ b.At P (s P)) (hc : Affords c ρq) (hd : Affords d σq)
    (h1 : a.w = c.w) (h2 : b.w = d.w)
    (cc : Concentrated c.w c.d n) (cd : Concentrated d.w d.d n)
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ v : A →ₗ[ℤ] B, v ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (v x) := by
  apply block haq hbq hap hbp _ u hu
  obtain ⟨e,he⟩ := hc.direct hd
  refine same_cells (ρq.prod σq) gp (ha.direct hb).models (s := s) ?_ (c.sum d) ?_
    e he (Box.together c.step c.square cc d.step d.square cd)
  · exact fun P => a.at_sum b (gp.to_subgroup P) (h P).1 (h P).2
  · funext i
    cases i with
    | inl x => exact congrFun h1 x
    | inr y => exact congrFun h2 y

end OrbitRank

end LieVertices

end
end CommutingLifts
