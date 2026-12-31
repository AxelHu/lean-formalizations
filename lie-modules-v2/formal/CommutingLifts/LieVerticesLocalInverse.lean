module
public import CommutingLifts.LieVerticesLocalCycles
public import CommutingLifts.LieVerticesPermutationEnd

/-!
# A linear endosplit retraction constructed inside the local subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X


open Cancellation Actual

section
attribute [local instance] action

theorem inverse {T : Type} [Group T] [Fintype T] [MulAction T X]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p T)
    {d : M} (hd : ∀ (g : T) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)
    {w : X → ℤ} (hw : ∀ (a : T) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup T, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    ∃ r : Inverses d, (∀ (g : T) x, r.upper (g • x) = g • r.upper x) ∧
      (∀ (g : T) x, r.lower (g • x) = g • r.lower x) ∧
      (∀ (a : K) x, r.upper (a • x) = a • r.upper x) ∧
      (∀ (a : K) x, r.lower (a • x) = a • r.lower x) := by
  let S : Subgroup T := ⊤
  have fix : ∀ g : S, g • d = d := fun g => fixes hd g.val
  have h := permutes (X := X) (K := K) S
  have ht := hp.to_subgroup S
  have hx := fixed_exact h fix ht sq (fun Q _ => loc Q)
  have hw' : ∀ (a : S) i, w (a • i) = w i := fun a => hw a.val
  obtain ⟨u,hu,eu⟩ := Cancellation.inverse h hw' fix ht sq step hx (s := 1) (one_mul _)
  obtain ⟨v,hv,ev⟩ := Cancellation.inverse h hw' fix ht sq step hx (s := -1) (by simp)
  simp only [plus] at eu
  simp only [minus] at ev
  exact ⟨⟨sq,u.toAddMonoidHom,v.toAddMonoidHom,eu,ev⟩,
    fun g => hu ⟨g,Subgroup.mem_top _⟩,fun g => hv ⟨g,Subgroup.mem_top _⟩,
    map_smul u,map_smul v⟩
end

variable [MulSemiringAction G (Matrix X X K)] (h : FixedMatrix.Permutes P X K)
    [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    {d : Matrix X X K} (hd : ∀ g : G, g • d = d) (sq : d*d = 0)

omit [Fintype G] in
include h in
theorem reindex (a : P) (x : M) : a • x = Matrix.reindexRingEquiv K (toPerm a) x := by
  ext i j
  obtain ⟨s,rfl⟩ := (toPerm (β := X) a).surjective i
  obtain ⟨t,rfl⟩ := (toPerm (β := X) a).surjective j
  exact (h a x s t).trans (by simp)

variable {A : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A]

include h hp in
theorem splitting {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n)
    (b : Homology (lin d) ≃ₗ[K] A) (hn : Inverses.Natural hd (actHom sq b)) :
    ∃ t : Split d (End K A), t.Equivariant P ∧ LinearSplit t ∧
      ∀ x : cycles d, t.proj x.val = read sq b x := by
  have he : ∀ (a : P) i j, d (a • i) (a • j) = d i j := by
    intro a i j
    have e := h a d i j
    rwa [show a • d = d from hd a.val] at e
  obtain ⟨r,hu,hl,su,sl⟩ := inverse hp he sq hw step loc
  have u : Commutes P r.upper := by
    intro a x
    rw [reindex h,reindex h]
    exact hu a x
  have l : Commutes P r.lower := by
    intro a x
    rw [reindex h,reindex h]
    exact hl a x
  exact ⟨_,r.equivar _ hd hn u l,of_linear r sq b su sl,r.proj_on _⟩

include h hp in
theorem permuted {t : Split d (End K A)} (ht : t.Equivariant P)
    (l : LinearSplit t) : EndoPermutation K P A := by
  let q : Matrix X X K →ₗ[K] End K A := { t.proj with map_smul' := l.1 }
  let s : End K A →ₗ[K] Matrix X X K := { t.sectionMap with map_smul' := l.2 }
  let e := asTable K X
  apply Packet.permuted hp (q.comp e.toLinearMap) (e.symm.toLinearMap.comp s)
    _ (fun g u => g • u)
  · intro g x
    have eq := ht.proj g (e x)
    rw [reindex h] at eq
    exact eq
  · intro g u
    have eq := ht.sectionMap g u
    rw [reindex h] at eq
    exact congrArg e.symm eq
  · intro v
    change q (e (e.symm (s v))) = _
    rw [e.apply_symm_apply]
    exact t.retract v

end LocalBasis

end LieVertices

end
end CommutingLifts
