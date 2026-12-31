module
public import CommutingLifts.LieVerticesLocalInverse

/-!
# Naturality of the local matrix algebra without a permutation action of the overgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X

open Actual
variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
variable {d : Matrix X X K} (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0)
variable [MulSemiringAction G (Matrix X X K)] (h : FixedMatrix.Permutes P X K)
    (hc : ∀ (g : G) (x : Matrix X X K), (g • x) * ρ g = ρ g * x)

include hd hc in
theorem fixed (g : G) : g • d = d := by
  have h := hc g d
  rw [← hd] at h
  have e := congrArg (· * ρ g⁻¹) h
  simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using e

include h hc hb in
theorem normal [Fintype G] (g : NormGroup P) (x : Brauer P M) :
    FixedMatrix.comparison hp h (normalAct g x) * weyl hb hp (toWeyl P g) =
      weyl hb hp (toWeyl P g) * FixedMatrix.comparison hp h x := by
  obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective x
  let n := conjugate g m
  have h₁ := stable (FixedMatrix.perm_entry h m)
  have h₂ := stable (FixedMatrix.perm_entry h n)
  change cut P n.val * cut P (ρ g.val) = cut P (ρ g.val) * cut P m.val
  rw [← cut_mul hp h₂ (moves hb g),← cut_mul hp (moves hb g) h₁]
  exact congrArg (cut P) (hc g.val m.val)

variable {A Y : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    (b : Homology (lin d) ≃ₗ[K] A)
    (u : Homology (lin (cut P d)) ≃ₗ[K] Y)


theorem natural (he : ∀ g : G, read sq b (lift hd g) = act K G A g) :
    Inverses.Natural (fixed hd hc) (actHom sq b) := by
  intro g x
  let y := Inverses.move (fixed hd hc) g x
  have eq : y * lift hd g = lift hd g * x := Subtype.ext (hc g x.val)
  change read sq b y = g • read sq b x
  apply scalars g (one_ne_zero : (1 : K) ≠ 0)
  rw [one_smul,← he,← map_mul,← map_mul,eq]

variable [Fintype G]

def iso {t : Split d (End K A)} (ht : t.Equivariant P) :
    Brauer P (End K A) ≃+* End K Y :=
  ht.descend.comparison.symm.trans
    ((onHomotopyEquiv (FixedMatrix.comparison hp h)
       (show (FixedMatrix.comparison hp h) ht.delta = cut P d from rfl)).trans
      (actHom (cut_square hp (fixed_cycle hb hd) sq) u))

include hc in
theorem equivariant {t : Split d (End K A)} (ht : t.Equivariant P)
    (hu : ∀ a : Weyl P, read (cut_square hp (fixed_cycle hb hd) sq) u
      (lift (commutes hb hp hd) a) = act K (Weyl P) Y a)
    (g : NormGroup P) (x : Brauer P (End K A)) :
    iso hb hp hd sq h u ht (normalAct g x) = toWeyl P g • iso hb hp hd sq h u ht x := by
  obtain ⟨a,rfl⟩ := ht.descend.comparison.surjective x
  rw [← ht.normalizer]
  unfold iso
  simp only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  let e := FixedMatrix.comparison hp h
  let f := onCycles e.toRingHom (show e ht.delta = cut P d from rfl)
  let y := f (onCycles (normalAct g) (ht.stable g) z)
  let r := read (cut_square hp (fixed_cycle hb hd) sq) u
  change r y = toWeyl P g • r (f z)
  have he : y * lift (commutes hb hp hd) (toWeyl P g) =
      lift (commutes hb hp hd) (toWeyl P g) * f z := Subtype.ext (normal hb hp h hc g z.val)
  apply scalars (toWeyl P g) (one_ne_zero : (1 : K) ≠ 0)
  rw [one_smul,← hu]
  exact (map_mul r _ _).symm.trans ((congrArg r he).trans (map_mul r _ _))

end LocalBasis

end LieVertices

end
end CommutingLifts
