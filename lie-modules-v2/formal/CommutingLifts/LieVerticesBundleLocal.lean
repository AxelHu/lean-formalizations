module
public import CommutingLifts.LieVerticesBundleNatural

/-!
# The dimension and norm of the fixed-point homology of an induced based complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G} [Field K] [Fintype G]
    [Fintype X] [MulAction P X] (a : Box.System P K X) [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [CharP K p] (gv : IsPGroup p V)

abbrev localH (V : Subgroup G) := Homology (lin (restriction V (induced a).d))

abbrev fibre (i : fixedPoints V (G ⧸ P)) :=
  Homology (lin (restriction (seen i) a.d))

theorem local_decompose :
    ∃ e : localH a V ≃ₗ[K] (∀ i : fixedPoints V (G ⧸ P), fibre a i),
      ∀ i (g : Weyl (seen i)) y, e (inner gv (induced a).hd (induced a).square
          (intoWeyl i g) y) i = inner (seen_p gv i) a.hd a.square g (e y i) := by
  obtain ⟨r⟩ := Retraction.exists_retraction
    (lin_sq (restricted_square gv (induced a).hd (induced a).square))
  let s (i : fixedPoints V (G ⧸ P)) := Classical.choice (Retraction.exists_retraction
    (lin_sq (restricted_square (seen_p gv i) a.hd a.square)))
  refine ⟨(small a V).decompose r s,?_⟩
  intro i g y
  exact (small a V).natural r s i (weylHom V _) (weylHom (seen i) X)
    (weyl_entries (induced a).hd) (weyl_entries a.hd)
    (restricted_square gv (induced a).hd (induced a).square)
    (restricted_square (seen_p gv i) a.hd a.square) (intoWeyl i g) g
    (back_label i g) y

include gv in
theorem local_dimension (m : ℕ) (h : ∀ i : fixedPoints V (G ⧸ P), finrank K (fibre a i) = m) :
    finrank K (localH a V) = Nat.card (fixedPoints V (G ⧸ P)) * m := by
  obtain ⟨e,_⟩ := local_decompose a gv
  rw [e.finrank_eq,Module.finrank_pi_fintype]
  simp only [h,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem local_vanish [Fintype (Weyl V)]
    (h : ∀ (i : fixedPoints V (G ⧸ P)) [Fintype (Weyl (seen i))],
      (∑ g : Weyl (seen i), inner (seen_p gv i) a.hd a.square g) = 0) :
    (∑ g : Weyl V, inner gv (induced a).hd (induced a).square g) = 0 := by
  obtain ⟨e,he⟩ := local_decompose a gv
  apply LinearMap.ext
  intro y
  apply e.injective
  rw [LinearMap.zero_apply,map_zero]
  funext i
  let : Fintype (Weyl (seen i)) := Fintype.ofFinite _
  exact restrict_norm (inner gv (induced a).hd (induced a).square)
    (inner (seen_p gv i) a.hd a.square) (intoWeyl i) (intoWeyl_injective i)
    ((LinearMap.proj i).comp e.toLinearMap) (he i) (h i) y

end Bundle

end LieVertices

end
end CommutingLifts
