module
public import CommutingLifts.LieVerticesGreenWeighted
public import CommutingLifts.LieVerticesGreenJoined

/-!
# From individual right translations to the signed convolution for every label.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}
    (gp : IsPGroup p P) (a : Box.System G K X) (b : Box.System G K Y)

variable {M S : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K (Weyl P)) U] [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]

local notation "B" => Ambient K G M P S
local notation "I" => indSpace K P S
local notation "C" => Room K (Weyl P) U

variable (f : a.H ≃ₗ[K] M) (g : b.H ≃ₗ[K] (indSpace K P S))
    (l : Homology (lin (restriction P a.d)) ≃ₗ[K] U)
    (m : Homology (lin (restriction P b.d)) ≃ₗ[K] (Weyl P → K))

variable {H : Subgroup G} {J D V : Type} [Group D] [AddCommGroup V] [Module K V]

def Rotation (z : G) (α : End K S) (w : Weyl P) (ε : K) : Prop :=
  ∃ (t : cycles b.d) (t' : cycles (restriction P b.d)),
    (∀ (u : G) i j, t.val (u • i) (u • j) = t.val i j) ∧
    t'.val = restriction P t.val ∧
    (∀ (v : indSpace K P S) (x : G), (read b.square g t v).val x = α (v.val (x*z))) ∧
    (∀ (v : Weyl P → K) (x : Weyl P),
      read (restricted_square gp b.hd b.square) m t' v x = ε * v (x*w))

variable [Fintype D] [DecidableEq D] (A : InducedCorner.Data K P H S D V)
    (a₀ : Chart (Weyl P) J D) (χ : D →* K) {ρ : Representation K D V} (q : Frame ρ)

variable [Fintype G] {c : Model K P (Ambient K G M P S) (Room K (Weyl P) U)}
    (hc : Tracks gp (a.sum b).hd (a.sum b).square (world a b f g) (point gp a b l m) c)

include hc

theorem assemble (e : ∀ d, A.coeff d = q.coeff d)
    (h : ∀ d : D, Rotation gp b g m (A.l d).val (A.σ (A.l d)) (a₀.inc d) (χ d)) :
    OnRight c A a₀ χ q := by
  unfold Rotation at h
  choose t t' hi hr hw hp using h
  let y := weighted A.coeff t
  let y' := weighted A.coeff t'
  have hy : ∀ (u : G) i j, y.val (u • i) (u • j) = y.val i j := by
    intro u i j
    simp only [y,weighted_entries,hi]
  have hy' : y'.val = restriction P y.val := by
    ext i j
    change y'.val i j = y.val i.val j.val
    simp only [y,y',weighted_entries,hr]
    rfl
  have hu : (full M A).val = east M (read b.square g y) := by
    apply congrArg (east M)
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    rw [A.proj_apply,show y = weighted A.coeff t from rfl,read_weighted]
    change _ = (indSpace K P S).subtype (∑ d, A.coeff d • read b.square g (t d) v) x
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro d _
    change _ = A.coeff d • (read b.square g (t d) v).val x
    rw [hw]
  intro v
  rw [pass_right gp a b f g l m hc y hy y' hy' _ hu v]
  refine Prod.ext rfl ?_
  funext x
  change read _ m y' (view v).2 x = _
  rw [show y' = weighted A.coeff t' from rfl,read_weighted,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [Pi.smul_apply,smul_eq_mul,hp,e]

end Green

end LieVertices

end
end CommutingLifts
