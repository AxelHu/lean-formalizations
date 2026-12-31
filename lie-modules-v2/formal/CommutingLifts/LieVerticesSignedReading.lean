module
public import CommutingLifts.LieVerticesPlaceCyclotomic
public import CommutingLifts.LieVerticesSignedCycleCount
public import CommutingLifts.LieVerticesSmithAnyBasis
public import CommutingLifts.LieVerticesEulerSmith

/-!
# Matching a signed integral monomial basis with the rational rank in the Smith profile.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Dynkin Smith Smith.Signs CycleCount
namespace SignedCycle

variable {n : ℕ} {X M : Type} [MulAction (Sn n) X] [AddCommGroup M]
    {ρ : Representation ℤ (Sn n) M} (b : Monomial ρ X) [Fintype X]
    {K : Type} [Field K] [CharZero K] {ξ : K}

def signs : Signs (Sn n) X := ⟨b.c,b.c_one,b.c_mul⟩

def rational : Monomial ((signs b).representation ℚ) X where
  basis := Pi.basisFun ℚ X
  c g x := Units.map (algebraMap ℤ ℚ).toMonoidHom (b.c g x)
  move g x := by
    rw [permutes,Units.coe_map]
    change _ = (algebraMap ℤ ℚ (b.c g x : ℤ)) • _
    rw [eq_intCast,Int.cast_smul_eq_zsmul]
    rfl

theorem read (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    rationalRank .left (signs b) (element ℤ n) = count b ξ := by
  change finrank ℚ ((signs b).push ℚ (element ℤ n)).range = _
  rw [← Signs.field_action,element,cast_initialProduct,← OrbitTorsion.extend_rank K]
  rw [← show element ℚ n = initialProduct ℚ n (n-1) from rfl,← base_element]
  refine CycleCount.rank_formula b (base (rational b) K) hn hξ ?_
  intro g x
  rw [← base_coeff]
  change algebraMap ℤ K (b.c g x : ℤ) = algebraMap ℚ K (algebraMap ℤ ℚ (b.c g x : ℤ))
  simp

include b in
theorem read_plain (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    rationalRank .left (plain (Sn n) X) (element ℤ n) = Fintype.card (Full n X) := by
  have h := read (stripped b 2 2) hn hξ
  rw [stripped_count b hn hξ] at h
  have he : signs (stripped b 2 2) = plain (Sn n) X := by
    have e : (stripped b 2 2).c = fun _ _ => 1 := by
      funext g x
      exact unsigned_coeff b g x
    have uniq (s t : Signs (Sn n) X) (h : s.sign = t.sign) : s = t := by
      cases s
      cases t
      congr
    exact uniq _ _ e
  rwa [he] at h

set_option maxHeartbeats 450000 in
theorem smith (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    {ι : Type} [Fintype ι] {r : ℕ}
    (c : Basis.SmithNormalForm (ρ.asAlgebraHom (element ℤ n)).range ι r) :
    r = Fintype.card (Full n X) + Fintype.card (NegativeHalf b) ∧
    (∀ i, (c.a i).natAbs = 1 ∨ (c.a i).natAbs = 2) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 1} = Fintype.card (Full n X) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 2} = Fintype.card (NegativeHalf b) := by
  have hp := Smith.local_iff.mp ((reduced_iff hn).mp (Euler.reduced hn))
  have h := signed_in_basis ρ b.basis (signs b) hn hp b.move c
  rwa [read b hn hξ,count_eq b hn hξ,read_plain b hn hξ,Nat.add_sub_cancel_left] at h

theorem integral_smith (hn : 1 ≤ n) {ι : Type} [Fintype ι] {r : ℕ}
    (c : Basis.SmithNormalForm (ρ.asAlgebraHom (element ℤ n)).range ι r) :
    r = Fintype.card (Full n X) + Fintype.card (NegativeHalf b) ∧
    (∀ i, (c.a i).natAbs = 1 ∨ (c.a i).natAbs = 2) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 1} = Fintype.card (Full n X) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 2} = Fintype.card (NegativeHalf b) :=
  smith b hn (Complex.isPrimitiveRoot_exp n (by omega)) c

end SignedCycle

end LieVertices

end
end CommutingLifts
