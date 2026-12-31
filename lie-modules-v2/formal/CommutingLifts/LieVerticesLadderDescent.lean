module
public import CommutingLifts.LieVerticesLadderCopies
public import CommutingLifts.LieVerticesHigherLocalBoundary

/-!
# Descending p-annihilation from localized coefficients on p-groups.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Fintype G]

theorem cancel_away {A : Type} [AddCommGroup A] (y : A) (s : (primeIdeal p).primeCompl)
    (hs : s.val • y = 0) (ht : IsPGroup p G) (hk : Fintype.card G • y = 0) : y = 0 := by
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp ht
  have hc : IsCoprime (p : ℤ) s.val := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
      fun h => s.property (Ideal.mem_span_singleton.mpr h)
  have hy : (p : ℤ)^a • y = 0 := by
    rw [← Nat.cast_pow,← ha,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul,hk]
  obtain ⟨u,v,h⟩ := hc.pow_left (m := a)
  calc
    y = (u * (p : ℤ)^a + v * s.val) • y := by rw [h,one_smul]
    _ = 0 := by rw [add_smul,mul_smul,mul_smul,hy,hs,smul_zero,smul_zero,add_zero]

theorem descend {S A M : Type} [CommRing S] [AddCommGroup A] [AddCommGroup M] [Module S M]
    (ρ : Rep ℤ G A) (σ : Rep S G M) (f : A →ₗ[ℤ] M)
    [IsLocalizedModule (primeIdeal p).primeCompl f]
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (ht : IsPGroup p G) (i : ℕ)
    (h : ∀ y : GroupH σ (i+1), p • y = 0) (x : GroupH ρ (i+1)) : p • x = 0 := by
  obtain ⟨s,hs⟩ := Localize.local_kill (primeIdeal p).primeCompl ρ σ f hf (i+1) p h x
  exact cancel_away _ s hs ht (order_killed ρ i _)

end LieLattice

end LieVertices

end
end CommutingLifts
