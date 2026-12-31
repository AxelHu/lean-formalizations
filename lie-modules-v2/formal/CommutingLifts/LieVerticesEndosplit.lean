module
public import CommutingLifts.LieVerticesConcentrated
public import CommutingLifts.LieVerticesEquivariantSplit

/-!
# From concentrated homology of every fixed subcomplex to the endosplit comparison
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

variable {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] (hp : IsPGroup p P)
    (sq : d*d = 0) (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated (fun i : fixedPoints Q X => w i.val)
      (d.submatrix Subtype.val Subtype.val : Matrix (fixedPoints Q X) (fixedPoints Q X) K) n)

open Differential

omit [Fintype G] in
include h hd hp sq loc in
theorem fixed_exact : FixedBelow P w d := by
  intro Q hQ
  obtain ⟨n,hn⟩ := loc Q hQ
  let H := Subgroup.inclusion hQ
  have hm : FixedMatrix.Permutes Q X K := fun a => h (H a)
  let x : invariantRing Q M := ⟨d,fun a => hd (H a)⟩
  have hh : x*x = 0 := Subtype.ext sq
  apply hn.exact
  let f := FixedMatrix.cut (hp.to_le hQ) hm
  exact (map_mul f x x).symm.trans ((congrArg f hh).trans (map_zero f))

theorem plus (d x : M) : diff d 1 x = border d x := by rw [diff_eq,border_eq,one_smul]

theorem minus (d x : M) : diff d (-1) x = comm d x := by
  rw [diff_eq,comm_eq,neg_smul,one_smul,sub_eq_add_neg]

include h hw hd hp sq step loc in
theorem has_inverses : ∃ t : Inverses d,
    Commutes P t.upper ∧ Commutes P t.lower := by
  have hx := fixed_exact h hd hp sq loc
  obtain ⟨u,hu,eu⟩ := inverse h hw hd hp sq step hx (s := 1) (one_mul _)
  obtain ⟨v,hv,ev⟩ := inverse h hw hd hp sq step hx (s := -1) (by simp)
  simp only [plus] at eu
  simp only [minus] at ev
  exact ⟨⟨sq,u.toAddMonoidHom,v.toAddMonoidHom,eu,ev⟩,hu,hv⟩

variable {A : Type} [Ring A] [MulSemiringAction G A]

include h hw hp sq step loc in
theorem splitting (hd : ∀ g : G, g • d = d) (E : Homotopy d ≃+* A)
    (hn : Inverses.Natural hd E) :
    ∃ t : Split d A, t.Equivariant P ∧ ∀ x : cycles d, t.proj x.val = Inverses.name E x := by
  obtain ⟨r,hu,hl⟩ := has_inverses h hw (fun a => hd a.val) hp sq step loc
  exact ⟨_,r.equivar E hd hn hu hl,r.proj_on E⟩

include h hw hp sq step loc in
theorem compare (hd : ∀ g : G, g • d = d) (E : Homotopy d ≃+* A)
    (hn : Inverses.Natural hd E) :
    Nonempty (Brauer P A ≃+* End K (Homology (FixedMatrix.fixedLinear P d))) := by
  obtain ⟨t,ht,_⟩ := splitting h hw hp sq step loc hd E hn
  exact ⟨FixedMatrix.localHomology hp h ht⟩

end Cancellation

end LieVertices

end
end CommutingLifts
