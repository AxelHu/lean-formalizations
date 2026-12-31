module
public import CommutingLifts.LieVerticesLocalAction

/-!
# The normalizer-equivariant endomorphism comparison for a permuted complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential Actual

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

local notation "M" => Matrix X X K


attribute [local instance] action

variable {d : Matrix X X K} {P : Subgroup G} [Fintype G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)

variable {A Y : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    (bP : Homology (lin (restriction P d)) ≃ₗ[K] Y)
    (heP : ∀ g : NormGroup P, ∃ c : K, c ≠ 0 ∧
      read (restricted_square hp hd sq) bP (cyclePerm (localPerm X g) (local_entries hd g)) =
        c • act K (Weyl P) Y (toWeyl P g))

def localIso {t : Split d (End K A)} (ht : t.Equivariant P) :
    Brauer P (End K A) ≃+* End K Y :=
  ht.descend.comparison.symm.trans
    ((onHomotopyEquiv (FixedMatrix.comparison hp (permutes P))
       (show (FixedMatrix.comparison hp (permutes P)) ht.delta = restriction P d from rfl)).trans
      (actHom (restricted_square hp hd sq) bP))

include heP in
theorem local_natural {t : Split d (End K A)} (ht : t.Equivariant P)
    (g : NormGroup P) (x : Brauer P (End K A)) :
    localIso hp hd sq bP ht (normalAct g x) =
      toWeyl P g • localIso hp hd sq bP ht x := by
  obtain ⟨a,rfl⟩ := ht.descend.comparison.surjective x
  rw [← ht.normalizer]
  unfold localIso
  simp only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  let F := FixedMatrix.comparison hp (permutes (X := X) (K := K) P)
  let f := onCycles F.toRingHom (show F ht.delta = restriction P d from rfl)
  exact read_move (restricted_square hp hd sq) bP (localPerm X g) (local_entries hd g)
    (toWeyl P g) (heP g) (f z) (f (onCycles (normalAct g) (ht.stable g) z))
    (comparison_entries hp g z.val)

open Cancellation

include hp hd sq heP in
theorem exists_model {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i)
    (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n)
    (b : Homology (lin d) ≃ₗ[K] A)
    (he : ∀ g : G, ∃ c : K, c ≠ 0 ∧
      read sq b (cyclePerm (toPerm g) (hd g)) = c • act K G A g) :
    Nonempty (Model K P A Y) := by
  obtain ⟨t,ht,_⟩ := splitting (permutes P) hw hp sq step loc (fixes hd)
    (actHom sq b) (global_natural hd sq b he)
  exact ⟨⟨_,local_natural hp hd sq bP heP ht⟩⟩

end FlagAction

end LieVertices

end
end CommutingLifts
