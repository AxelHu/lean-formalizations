module
public import CommutingLifts.LieVerticesFiltration

/-!
# Local exactness below degree zero gives an equivariant inverse modulo all proper transfers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module

namespace Cancellation

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction G X] [MulSemiringAction G (Matrix X X K)]
    (h : FixedMatrix.Permutes P X K)

local notation "M" => Matrix X X K

variable {d : Matrix X X K} {w : X → ℤ}
    (hw : ∀ (g : P) i, w (g • i) = w i)
    (hd : ∀ g : P, g • d = d)

include h hw in
theorem low_equivariant (k : ℤ) : Commutes P (Low (K := K) w k).toAddMonoidHom := by
  intro g x
  change Low w k (g • x) = g • Low w k x
  ext i j
  obtain ⟨a,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 i
  obtain ⟨b,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 j
  rw [h,low_entry,low_entry,h,hw,hw]

include h hd in
theorem diff_equivariant (s : K) : Commutes P (diff d s).toAddMonoidHom := by
  intro g x
  change diff d s (g • x) = g • diff d s x
  rw [diff_eq,diff_eq,smul_add,smul_compat h,smul_mul',smul_mul',hd]

def ExactBelow (w : X → ℤ) (d : M) : Prop :=
  ∀ s : K, s*s = 1 → ∀ x : M, Bounded w (-1) x → diff d s x = 0 →
    ∃ y : M, diff d (-s) y = x

def FixedBelow (P : Subgroup G) (w : X → ℤ) (d : M) : Prop :=
  ∀ Q ≤ P, ExactBelow (fun i : fixedPoints Q X => w i.val)
    (d.submatrix Subtype.val Subtype.val : Matrix (fixedPoints Q X) (fixedPoints Q X) K)

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

include h hp in
theorem cut_diff (D x : invariantRing P M) (s : K) :
    (diff D.val s x.val).submatrix Subtype.val Subtype.val =
      diff (FixedMatrix.cut hp h D) s (FixedMatrix.cut hp h x) := by
  ext i j
  rw [diff_eq,diff_eq,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,FixedMatrix.multiply hp h D x i j,
    FixedMatrix.multiply hp h x D i j,Matrix.mul_apply,Matrix.mul_apply]
  rfl

variable [Fintype G]

include h hp hd hw in
theorem approx_here {k : ℤ} (hk : k < 0) (step : Step w d)
    (loc : ExactBelow (fun i : fixedPoints P X => w i.val)
      (d.submatrix Subtype.val Subtype.val : Matrix (fixedPoints P X) (fixedPoints P X) K))
    {s : K} (hs : s*s = 1)
    (x : invariantRing P M) (hb : Bounded w k x.val) (hc : diff d s x.val = 0) :
    ∃ y : invariantRing P M, Small P (x.val - diff d (-s) (Low w (k+1) y.val)) := by
  let D : invariantRing P M := ⟨d,hd⟩
  let cut := FixedMatrix.cut hp h
  have h0 : diff (cut D) s (cut x) = 0 := by
    rw [← cut_diff h hp D x]
    change (diff d s x.val).submatrix _ _ = _
    rw [hc]
    rfl
  have hn : Bounded (fun i : fixedPoints P X => w i.val) (-1) (cut x) :=
    fun i j hij => hb i.val j.val (by change -1 < w i.val - w j.val at hij; omega)
  obtain ⟨u,hu⟩ := loc s hs (cut x) hn h0
  obtain ⟨y,rfl⟩ := FixedMatrix.onto hp h u
  let z := diff d (-s) y.val
  let v : invariantRing P M := ⟨z,by
    intro g
    exact ((diff_equivariant h hd (-s)) g y.val).symm.trans
      (congrArg (diff d (-s)) (y.property g))⟩
  have he : cut v = cut x := (cut_diff h hp D y (-s)).trans hu
  have hs' : Small P (x.val-z) := FixedMatrix.kernel hp h (m := x-v)
    (by rw [map_sub,show FixedMatrix.cut hp h v = _ from he,sub_self])
  refine ⟨y,?_⟩
  rw [← step.low_diff,← hb.low_eq,← map_sub]
  exact hs'.map (Low w k).toAddMonoidHom (low_equivariant h hw k)

end Cancellation

end LieVertices

end
end CommutingLifts
