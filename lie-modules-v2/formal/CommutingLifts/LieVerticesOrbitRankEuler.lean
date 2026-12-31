module
public import CommutingLifts.LieVerticesOrbitRankOpposite

/-!
# Rational Euler count from homology in arbitrary characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction
namespace OrbitRank

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {w : X → ℤ} {n : ℤ} {d : Matrix X X K}

theorem count (hd : Step w d) (hs : d*d = 0) (c : Concentrated w d n) :
    (∑ i, (-1 : ℚ) ^ w i) = (-1 : ℚ) ^ n * finrank K (Homology (lin d)) := by
  have hr := hom_dim (lin d) (lin_sq hs)
  rw [rank_parity _ _ (lin_sq hs) (select_proj K w n) (select_flip hd n)
    (select_acyclic hd hs c), select_rank, finrank_pi] at hr
  have count := Fintype.sum_subtype_add_sum_subtype (opp w n) (fun _ : X => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at count
  have e : Fintype.card {i // ¬opp w n i} =
      finrank K (Homology (lin d)) + Fintype.card {i // opp w n i} := by omega
  have a (i : {i // opp w n i}) : (-1 : ℚ) ^ w i.val = -((-1 : ℚ) ^ n) :=
    signs n _ i.property
  have b (i : {i // ¬opp w n i}) : (-1 : ℚ) ^ w i.val = (-1 : ℚ) ^ n :=
    not_not.mp i.property
  rw [← Fintype.sum_subtype_add_sum_subtype (opp w n) (fun i => (-1 : ℚ) ^ w i)]
  simp only [a,b,sum_const,card_univ,nsmul_eq_mul,e,Nat.cast_add]
  ring

end OrbitRank

end LieVertices

end
end CommutingLifts
