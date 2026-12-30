module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Two-arrow detection on the summands left after removing free squares
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Detection

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A bounded-below direct sum of graded pieces can be filtered by degrees ≤ i.
After removing the free squares all products of two arrows vanish. -/
structure Reduced (M : Type*) [AddCommGroup M] where
  low : M →+ M
  high : M →+ M
  deg : ℤ → AddSubgroup M
  bounded : ∀ i : ℤ, i < 0 → ∀ x ∈ deg i, x = 0
  exhaustive : ∀ x, ∃ i, x ∈ deg i
  lowers : ∀ i, ∀ x ∈ deg i, low x ∈ deg (i-1)
  ll : ∀ x, low (low x) = 0
  lh : ∀ x, low (high x) = 0
  hl : ∀ x, high (low x) = 0
  hh : ∀ x, high (high x) = 0

variable {A : Reduced M} {B : Reduced N}

def Joint (A : Reduced M) (x : M) := A.low x = 0 ∧ A.high x = 0

/-- The four ordinary homology conditions. Only the high arrow needs the
filtration bound. These hold for the sums through degree i of any graded
isomorphism on both homologies. -/
structure Comparison (A : Reduced M) (B : Reduced N) where
  f : M →+ N
  respects : ∀ i, ∀ x ∈ A.deg i, f x ∈ B.deg i
  low : ∀ x, f (A.low x) = B.low (f x)
  high : ∀ x, f (A.high x) = B.high (f x)
  low_inj : ∀ x, A.low x = 0 → ∀ y, f x = B.low y → ∃ u, x = A.low u
  low_surj : ∀ y, B.low y = 0 → ∃ x v, A.low x = 0 ∧ y = f x + B.low v
  high_inj : ∀ i, ∀ x ∈ A.deg i, A.high x = 0 →
    ∀ y ∈ B.deg (i-1), f x = B.high y → ∃ u ∈ A.deg (i-1), x = A.high u
  high_surj : ∀ i, ∀ y ∈ B.deg i, B.high y = 0 →
    ∃ x ∈ A.deg i, ∃ v ∈ B.deg (i-1), A.high x = 0 ∧ y = f x + B.high v

variable (F : Comparison A B)

/-- Exact lifting at a pair of adjacent terms for the low arrow. -/
theorem Comparison.lift (x : M) (hx : A.low x = 0) (y : N) (hy : F.f x = B.low y) :
    ∃ u v, x = A.low u ∧ y = F.f u + B.low v := by
  obtain ⟨u,rfl⟩ := F.low_inj x hx y hy
  have h : B.low (y - F.f u) = 0 := by rw [map_sub, ← F.low u, hy, sub_self]
  obtain ⟨z,v,hz,he⟩ := F.low_surj _ h
  refine ⟨u+z,v,by rw [map_add, hz, add_zero], ?_⟩
  rw [map_add, add_assoc, ← he, add_comm, sub_add_cancel]

theorem Comparison.lift_high (i : ℤ) (x : M) (hi : x ∈ A.deg i)
    (hx : A.high x = 0) (h : F.f x = 0) :
    ∃ u ∈ A.deg (i-1), ∃ v ∈ B.deg (i-2), x = A.high u ∧ F.f u = B.high v := by
  obtain ⟨u,hu,rfl⟩ := F.high_inj i x hi hx 0 (zero_mem _) (by rw [h,map_zero])
  obtain ⟨z,hz,v,hv,hz',he⟩ := F.high_surj (i-1) (F.f u)
    (F.respects _ u hu) (by rwa [← F.high])
  refine ⟨u-z, (A.deg _).sub_mem hu hz,v,?_,by rw [map_sub,hz',sub_zero],?_⟩
  · simpa only [show i-1-1=i-2 by omega] using hv
  · rw [map_sub,he,add_sub_cancel_left]

/-- Detection on the intersection of the two cycle groups. -/
def Comparison.Sharp (i : ℤ) : Prop :=
  (∀ x ∈ A.deg i, Joint A x → F.f x = 0 → x = 0) ∧
    (∀ y ∈ B.deg i, Joint B y → ∃ x, Joint A x ∧ y = F.f x)

theorem Comparison.descend {i : ℤ} (h : ∀ j < i, F.Sharp j)
    {j : ℤ} (hj : j ≤ i) (x : M) (hx : x ∈ A.deg j)
    (e : B.low (F.f x) = 0) : A.low x = 0 :=
  (h (j-1) (by omega)).1 _ (A.lowers _ _ hx)
    ⟨A.ll x,A.hl x⟩ (by rw [F.low,e])

theorem Comparison.lift_image {i : ℤ} (h : ∀ j < i, F.Sharp j)
    {j : ℤ} (hj : j ≤ i) (v : N) (hv : v ∈ B.deg j) :
    ∃ w, F.f (A.high w) = B.high v := by
  obtain ⟨u,hu,he⟩ := (h (j-1) (by omega)).2 _
    (B.lowers _ _ hv) ⟨B.ll v,B.hl v⟩
  obtain ⟨w,z,_,hz⟩ := F.lift u hu.1 v he.symm
  exact ⟨w, by rw [F.high,hz,map_add,B.hl,add_zero]⟩

theorem Comparison.step (i : ℤ) (h : ∀ j < i, F.Sharp j) : F.Sharp i := by
  constructor
  · intro x hi hx he
    obtain ⟨u,hu,v,hv,rfl,he'⟩ := F.lift_high i x hi hx.2 he
    have hl := F.descend h (by omega) u hu (by rw [he',B.lh])
    obtain ⟨w,hw⟩ := F.lift_image h (by omega) v hv
    obtain ⟨z,hz⟩ := F.low_inj (u-A.high w) (by rw [map_sub,hl,A.lh,sub_zero])
      0 (by rw [map_sub,he',hw,sub_self,map_zero])
    have hu' : u = A.low z + A.high w := sub_eq_iff_eq_add.mp hz
    rw [hu',map_add,A.hl,A.hh,add_zero]
  · intro y hy hcy
    obtain ⟨u,hu,v,hv,hu',he⟩ := F.high_surj i y hy hcy.2
    have hl := F.descend h le_rfl u hu (by
      have w := hcy.1
      rwa [he, map_add, B.lh, add_zero] at w)
    obtain ⟨w,hw⟩ := F.lift_image h (by omega) v hv
    exact ⟨u+A.high w, ⟨by rw [map_add,hl,A.lh,add_zero],
      by rw [map_add,hu',A.hh,add_zero]⟩, by rw [map_add,hw,he]⟩

theorem Comparison.sharp (i : ℤ) : F.Sharp i := by
  suffices aux : ∀ n : ℕ, ∀ j : ℤ, j < n → F.Sharp j from
    aux (i.toNat+1) _ (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : j < 0 := by omega
    exact ⟨fun x hx _ _ => A.bounded j hj' _ hx, fun y hy _ =>
      ⟨0,⟨map_zero _,map_zero _⟩, by rw [B.bounded _ hj' y hy,map_zero]⟩⟩
  | succ n ih =>
    intro j hj
    exact F.step j fun k hk => ih k (by omega)

theorem Comparison.kernel (x : M) (hx : Joint A x) (he : F.f x = 0) : x = 0 := by
  obtain ⟨i,hi⟩ := A.exhaustive x
  exact (F.sharp i).1 _ hi hx he

theorem Comparison.image (y : N) (hy : Joint B y) : ∃ x, Joint A x ∧ y = F.f x := by
  obtain ⟨i,hi⟩ := B.exhaustive y
  exact (F.sharp i).2 _ hi hy

/-- Both comparisons together force an actual isomorphism on the reduced
objects. No interval theorem or choice of a decomposition is needed here. -/
theorem Comparison.bijective : Function.Bijective F.f := by
  constructor
  · intro x y he
    have hz : F.f (x-y) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    refine F.kernel _ ⟨F.kernel _ ⟨A.ll _,A.hl _⟩ ?_,F.kernel _ ⟨A.lh _,A.hh _⟩ ?_⟩ hz
    · rw [F.low,hz,map_zero]
    · rw [F.high,hz,map_zero]
  · intro y
    obtain ⟨x,hx,he⟩ := F.image (B.low y) ⟨B.ll _,B.hl _⟩
    obtain ⟨u,v,_,hv⟩ := F.lift x hx.1 y he.symm
    obtain ⟨w,_,hw⟩ := F.image (B.low v) ⟨B.ll _,B.hl _⟩
    exact ⟨u+w, by rw [map_add,← hw,← hv]⟩

end Detection

end LieProportions

end
end CommutingLifts
