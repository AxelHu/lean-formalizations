module
public import CommutingLifts.LieVerticesPositiveAffine
public import CommutingLifts.LieVerticesHigherDyadic
public import CommutingLifts.LieVerticesCycloQuotPrime

/-!
# Positive cohomology at an arbitrary primitive root and the merged dyadic profile
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting

variable {G : Type} [Group G] [Fintype G]

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsPrincipalIdealRing R]
    {a : ℕ} (h : Source.Elementary G p)

def pSeries (p a : ℕ) : PS :=
  X * ((1-X) * P p (a+1) - (Higher.Series.size p a : PS)) * (1+X)⁻¹

def rootSeries (p a : ℕ) : PS := X^2 * P p (a+1) * (1+X)⁻¹

omit [IsPrincipalIdealRing R] [CharZero R] [IsDomain R] in
theorem primitive (τ : B p →* Rˣ) (hn : τ (s p) ≠ 1) :
    IsPrimitiveRoot (τ (s p) : R) p := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime _ (fun e => hn (Units.ext e))
  have he : (s p) ^ Fintype.card (B p) = 1 := pow_card_eq_one
  rw [PrimeLine.card] at he
  rw [← Units.val_pow_eq_pow_val,← map_pow,he,map_one,Units.val_one]

theorem both (ha : height p G = a+1) (χ : G →* Rˣ) (hn : χ ≠ 1)
    {ζ : R} (hz : IsPrimitiveRoot ζ p) :
    ∃ f g : ℕ → ℕ, positive f = pSeries p a ∧ positive g = rootSeries p a ∧
      ∀ i, Nonempty (GroupH (twistBy (h.translation R) χ) (i+1) ≃ₗ[R]
        Higher.Powers.Blocks (p : R) (1-ζ) (f i) (g i)) := by
  obtain ⟨τ,ht,⟨l⟩⟩ := h.twisted R ha χ hn
  have hh := CycloQuot.associated_factor (primitive τ ht) ((mem_primitiveRoots hp.out.pos).mpr hz)
  let e : Reduction (Character.q τ (s p)) R ≃ₗ[R] Reduction (1-ζ) R :=
    sameFactor hh.dvd hh.symm.dvd
  refine ⟨l.f,l.g,(twist_series l).1,(twist_series l).2,fun i => ⟨?_⟩⟩
  exact (l.profile.positive i).trans (LinearEquiv.prodCongr
    (LinearEquiv.refl _ _) (LinearEquiv.piCongrRight fun _ => e))

omit [Fact p.Prime] in
theorem total (p a : ℕ) :
    pSeries p a + rootSeries p a = X * (P p (a+1) - (Higher.Series.size p a : PS)) * (1+X)⁻¹ := by
  unfold pSeries rootSeries
  ring

theorem merged (d : Source.Elementary G 2) (ha : height 2 G = a+1)
    (χ : G →* Rˣ) (hn : χ ≠ 1) :
    ∃ u : ℕ → ℕ, positive u =
      X * (P 2 (a+1) - (Higher.Series.size 2 a : PS)) * (1+X)⁻¹ ∧
      ∀ i, Nonempty (GroupH (twistBy (d.translation R) χ) (i+1) ≃ₗ[R]
        (Fin (u i) → Reduction (2 : R) R)) := by
  obtain ⟨τ,ht,⟨l⟩⟩ := d.twisted R ha χ hn
  have he := Character.dyadic τ (s 2) ht (PrimeLine.card 2)
  refine ⟨fun i => l.f i + l.g i,?_,fun i => ⟨l.merged (by simpa using he) i⟩⟩
  rw [add_columns,(twist_series l).1,(twist_series l).2]
  exact total 2 a

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
