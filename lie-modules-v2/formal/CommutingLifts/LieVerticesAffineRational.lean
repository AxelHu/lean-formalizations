module
public import CommutingLifts.LieVerticesIntegralLieChange

/-!
# Trace of translation on rational affine homology, including the zero space.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction
open Flags Flags.Flat Flags.Flat.Shift Flags.Symmetry
open scoped Flags.Boolean Flags.Partition
namespace OrbitRank

variable {G V : Type} [Group G] [AddCommGroup V] [Fintype G] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (s : Shift G V) (reg : Function.Bijective s.move) (gp : IsPGroup p G)

include reg in
omit [Fintype G] in
theorem affine_degree (K : Type) [Field K] :
    letI := s.symmetry (ZMod p)
    let b := down G (AffineSubspace (ZMod p) V) K
    Concentrated b.w b.d ((height p G : ℤ)+1) := by
  let := s.symmetry (ZMod p)
  obtain ⟨a,ha⟩ := Flat.matching (V := V) (R := ZMod p)
  have h := (a.matching K ha).reverse.concentrated (chain_step K)
    (Morse.Matching.transpose_sq (Flags.square K _ _))
  rw [neg_neg, s.shift_rank reg] at h
  exact h

include reg gp in
theorem affine_trace (g : G) :
    letI := s.symmetry (ZMod p)
    LinearMap.trace ℚ _ (s.homology (p := p) ℚ g) =
      (-1 : ℚ) ^ (height p (Subgroup.zpowers g) : ℤ) *
        level (down G (AffineSubspace (ZMod p) V) (ZMod p)) (Subgroup.zpowers g) := by
  let := s.symmetry (ZMod p)
  let P := Subgroup.zpowers g
  let a := down G (AffineSubspace (ZMod p) V) (ZMod p)
  let b := down G (AffineSubspace (ZMod p) V) ℚ
  have hq : (-1 : ℚ)^((height p G : ℤ)+1) * LinearMap.trace ℚ _ (s.homology (p := p) ℚ g) =
      alt a.w P := Euler.euler_trace b (affine_degree s reg ℚ) g
  have hc := level_count (gp.to_subgroup P) (s.chains_at (ZMod p) (gp.to_subgroup P) reg)
  apply mul_left_cancel₀ (zpow_ne_zero ((height p G : ℤ)+1) (show (-1 : ℚ) ≠ 0 by norm_num))
  rw [hq]
  refine hc.trans ?_
  rw [← mul_assoc,← zpow_add₀ (show (-1 : ℚ) ≠ 0 by norm_num)]
  have hz : (height p G : ℤ) - height p P + 1 =
      (height p G : ℤ) + 1 + - (height p P : ℤ) := by omega
  rw [hz,zpow_add₀ (show (-1 : ℚ) ≠ 0 by norm_num),zpow_neg,← inv_zpow,inv_neg_one,
    ← zpow_add₀ (show (-1 : ℚ) ≠ 0 by norm_num)]

end OrbitRank

end LieVertices

end
end CommutingLifts
