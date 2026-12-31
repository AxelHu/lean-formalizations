module
public import CommutingLifts.LieVerticesTraceDual

/-!
# Regularity of both signed differentials, equivariantly and without semisimplicity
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

include h in
theorem trace_inv (g : P) (x : M) : Matrix.trace (g • x) = Matrix.trace x := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp (toPerm (β := X) g) (fun i => (g • x : M) i i)]
  exact sum_congr rfl fun i _ => h g x i i

include h in
theorem dual_commutes {t : End K M} (ht : Commutes P t.toAddMonoidHom) :
    Commutes P (dual t).toAddMonoidHom := by
  intro g x
  change dual t (g • x) = g • dual t x
  apply detects
  intro z
  obtain ⟨y,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun u : M => g • u)).2 z
  rw [duality,show t (g • y) = g • t y from ht g y,← smul_mul',← smul_mul',
    trace_inv h,trace_inv h,duality]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] (hp : IsPGroup p P)
    (sq : d*d = 0) (step : Step w d) (loc : FixedBelow P w d)

include h hw hd hp sq step loc in
theorem inverse {s : K} (hs : s*s = 1) :
    ∃ t : End K M, Commutes P t.toAddMonoidHom ∧
    ∀ x : M, diff d s (t (diff d s x)) = diff d s x := by
  obtain ⟨t,ht,hh⟩ := half_inverse h hw hd hp sq step loc hs
  refine ⟨t + s • dual t,?_,dual_inverse step hs hh⟩
  intro g x
  change t (g • x) + s • dual t (g • x) = g • (t x + s • dual t x)
  rw [show t (g • x) = g • t x from ht g x,smul_add,smul_compat h,
    show dual t (g • x) = g • dual t x from dual_commutes h ht g x]

end Cancellation

end LieVertices

end
end CommutingLifts
