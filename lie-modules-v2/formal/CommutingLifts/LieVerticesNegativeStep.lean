module
public import CommutingLifts.LieVerticesFixedNegative

/-!
# Inductive splitting at a negative cut of the filtered endomorphism complex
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
    (sq : d*d = 0) (step : Step w d) (loc : FixedBelow P w d)

/-- An equivariant choice of primitives for all cycles up to this cut. -/
def Fills (P : Subgroup G) (w : X → ℤ) (d : M) (s : K) (k : ℤ) :=
  ∃ r : End K M, Commutes P r.toAddMonoidHom ∧
    (∀ x : M, Bounded w (k+1) (r x)) ∧
    ∀ x : M, Bounded w k x → diff d s x = 0 → diff d (-s) (r x) = x

include h hw hd hp sq step loc in
theorem next_cut {k : ℤ} (hk : k < 0) {s : K} (hs : s*s = 1)
    (prev : Fills P w d (-s) (k-1)) : Fills P w d s k := by
  obtain ⟨r,hr,br,er⟩ := prev
  simp only [sub_add_cancel,neg_neg] at br er
  let t := Low (K := K) w k
  let f := diff d s
  let b := diff d (-s)
  let g := b * Low w (k+1)
  let e : End K M := t - r*f*t
  have ev (x : M) : e x = t x - r (f (t x)) := rfl
  have eg (x : M) : Bounded w k (g x) := by
    have hu := step.lower (-s) (low_bound w (k+1) x)
    rw [show k+1-1 = k by omega] at hu
    exact hu
  have ee (x : M) : Bounded w k (e x) := (low_bound w k x).sub (br _)
  have ce (x : M) : f (e x) = 0 := by
    have hu := er (f (t x)) (step.lower s (low_bound w k x)) (diff_reverse sq s (t x))
    rw [ev,map_sub,show f (r (f (t x))) = _ from hu,sub_self]
  have section_on (x : M) (hx : Bounded w k x) (hz : f x = 0) : e x = x := by
    rw [ev,show t x = x from hx.low_eq,hz,map_zero,sub_zero]
  have hf (a : P) (x : M) : f (a • x) = a • f x := diff_equivariant h hd s a x
  have ht (a : P) (x : M) : t (a • x) = a • t x := low_equivariant h hw k a x
  have he : Commutes P e.toAddMonoidHom := by
    intro a x
    change e (a • x) = a • e x
    rw [ev,ev,ht,hf,show r (a • f (t x)) = a • r (f (t x)) from hr a _,smul_sub]
  have hg : Commutes P g.toAddMonoidHom := by
    intro a x
    exact (congrArg b (show Low w (k+1) (a • x) = a • Low w (k+1) x from
      low_equivariant h hw (k+1) a x)).trans (diff_equivariant h hd (-s) a _)
  have approx (Q : Subgroup G) (hQ : Q ≤ P) (x : invariantRing Q M) :
      ∃ y : invariantRing Q M, Small Q (e x.val - g y.val) := by
    let v : invariantRing Q M := ⟨e x.val,fun a =>
      (he.restrict hQ a x.val).symm.trans (congrArg e (x.property a))⟩
    let H := Subgroup.inclusion hQ
    have hm : FixedMatrix.Permutes Q X K := fun a => h (H a)
    exact approx_here hm (fun a => hw (H a)) (fun a => hd (H a))
      (hp.to_le hQ) hk step (loc Q hQ) hs v (ee _) (ce _)
  obtain ⟨u,hu,gu⟩ := solve h hg he (fun x => section_on _ (ee x) (ce x))
    (fun x => section_on _ (eg x) (diff_zero sq s _)) approx
  refine ⟨Low w (k+1) * u,?_,fun x => low_bound _ _ _,?_⟩
  · intro a x
    exact (congrArg (Low w (k+1)) (show u (a • x) = a • u x from hu a x)).trans
      (low_equivariant h hw (k+1) a _)
  · intro x hx hz
    exact (LinearMap.congr_fun gu x).trans (section_on x hx hz)

include h hw hd hp sq step loc in
theorem fills_negative {k : ℤ} (hk : k < 0) {s : K} (hs : s*s = 1) :
    Fills P w d s k := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun a : X × X => w a.1 - w a.2)).bddBelow
  suffices ∀ (n : ℕ) (l : ℤ), l < 0 → l < b + n →
      ∀ r : K, r*r = 1 → Fills P w d r l from
    this (k-b+1).toNat k hk (by omega) s hs
  intro n
  induction n with
  | zero =>
    intro l _ hl r _
    refine ⟨0,fun g _ => (smul_zero g).symm,fun _ _ _ _ => rfl,?_⟩
    intro x hx _
    have hz : x = 0 := by
      ext i j
      have h₀ : b ≤ w i - w j := hb (Set.mem_range_self (f :=
        fun a : X × X => w a.1 - w a.2) (i,j))
      exact hx _ _ (by omega)
    rw [hz,LinearMap.zero_apply,map_zero]
  | succ n ih =>
    intro l hl h' r hr
    exact next_cut h hw hd hp sq step loc hl hr
      (ih (l-1) (by omega) (by omega) (-r) (by rw [neg_mul_neg,hr]))

include h hw hd hp sq step loc in
theorem half_inverse {s : K} (hs : s*s = 1) :
    ∃ t : End K M, Commutes P t.toAddMonoidHom ∧ ∀ x : M,
      diff d s (t (diff d s x)) = Low w (-1) (diff d s x) := by
  obtain ⟨r,hr,_,er⟩ := fills_negative h hw hd hp sq step loc (k := -1) (by decide)
    (s := -s) (by rw [neg_mul_neg,hs])
  rw [neg_neg] at er
  refine ⟨r * Low w (-1),?_,?_⟩
  · intro g x
    exact (congrArg r (show Low w (-1) (g • x) = g • Low w (-1) x from
      low_equivariant h hw (-1) g x)).trans (hr g _)
  · intro x
    apply er _ (low_bound w (-1) (diff d s x))
    rw [step.low_diff,diff_reverse sq]

end Cancellation

end LieVertices

end
end CommutingLifts
