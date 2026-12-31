module
public import CommutingLifts.LieVerticesGreenLift

/-!
# One mixed Brauer comparison handles every projective label.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction
namespace Green

variable {G X Y K : Type} [Group G] {P H : Subgroup G} [MulAction P Y] [MulAction H Y]
    (j : P ≤ H) (k : H ≤ NormGroup P) (agree : ∀ p : P, ∀ x : Y,
      Subgroup.inclusion j p • x = p • x)

variable [Field K] [Fintype G] [Fintype Y] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (gp : IsPGroup p P) [Fintype (Weyl P)]
    (b : Box.System P K Y)
    (hD : ∀ (h : H) x y, b.d (h • x) (h • y) = b.d x y)
    {S : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    (e : b.H ≃ₗ[K] S) (χ : G →* K) (hs : ∀ g, χ g * χ g = 1)
    (σ : Representation K H S) (ε : H → K)
    (ext : ∀ (p : P) (x : S), σ (Subgroup.inclusion j p) x = act K P S p x)
    (readH : ∀ h : H, read b.square e (cyclePerm (toPerm h) (hD h)) = χ h.val • σ h)
    (m : Homology (lin (restriction (⊤ : Subgroup P) b.d)) ≃ₗ[K] K)
    (readF : ∀ (h : H) x, read (restricted_square (gp.to_subgroup ⊤) b.hd b.square)
      m (cyclePerm (Cells.lift j k agree h).onFibre
        ((Cells.lift j k agree h).fibre_entries b (hD h))) x = ε h * x)

variable [MulAction G X] [Fintype X] [DecidableEq X] (a : Box.System G K X)
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K (Weyl P)) U] [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]
    (f : a.H ≃ₗ[K] M)
    (l : Homology (lin (restriction P a.d)) ≃ₗ[K] U)
    (hf : ∀ u : G, read a.square f (cyclePerm (toPerm u) (a.hd u)) = χ u • act K G M u)
    (hl : ∀ u : NormGroup P, read (restricted_square gp a.hd a.square) l
      (cyclePerm (localPerm _ u) (local_entries a.hd u)) = act K (Weyl P) U (toWeyl P u))

local notation "B" => Ambient K G M P S
local notation "C" => Room K (Weyl P) U

def ReadsAll (c : Model K P B C) : Prop :=
  ∀ {I D V : Type} [Group D] [Fintype D] [DecidableEq D] [AddCommGroup V] [Module K V]
    (A : InducedCorner.Data K P H S D V)
    (r : Chart (Weyl P) I D) (o : D →* K) {ρ : Representation K D V} (q : Frame ρ),
    A.σ = σ → (∀ d, A.coeff d = q.coeff d) →
    (∀ d, r.inc d = toWeyl P (Subgroup.inclusion k (A.l d))) →
    (∀ d, o d = ε (A.l d)) → OnRight c A r o q

include readH readF ext hf hl hs in
theorem common_action (matchDeg : ∀ Q ≤ P, ∃ n, a.At Q n ∧ (Bundle.induced b).At Q n) :
    ∃ c : Model K P B C, Aligned c ∧ ReadsAll k σ ε c := by
  have he := Cells.lift_restrict j agree b hD e χ σ ext readH
  let g := Cells.globalMap b e χ hs he
  let m' := Cells.localMap b gp m
  obtain ⟨c,hc⟩ := compare gp a (Bundle.induced b) f g l m' χ hf
    (Cells.global_left b e χ hs he) hl (Cells.local_left b gp m)
    (fun u => left_ne_zero_of_mul (by rw [hs]; exact one_ne_zero)) matchDeg
  refine ⟨c,aligned _ _ _ _ _ _ _ hc,?_⟩
  intro I D V _ _ _ _ _ A r o ρ q hσ hq hr ho
  apply assemble gp a (Bundle.induced b) f g l m' A r o q hc hq
  intro d
  rw [hσ,hr,ho]
  exact Cells.rotation b gp m (Cells.lift j k agree (A.l d)) (hD _) (ε _) (readF _)
    e χ hs he _ (readH _)

end Green

end LieVertices

end
end CommutingLifts
