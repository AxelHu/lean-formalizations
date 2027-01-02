module
public import PrefixChoice.RigidCross

/-!
# Simultaneous recombination of all the polynomial factors
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {J : Type} [Fintype J] {T : Channel ι 𝕜} {A : J → Type}

/-- The formal variables have been restricted to a pair of
endpoints. We allow a common scalar arising from the normalization. -/
structure Coordinates (T : Channel ι 𝕜) (A : J → Type) where
  address : ι → ∀ j, A j
  scalar : 𝕜
  entry : ∀ j, A j → A j → 𝕜[X]
  eqn : ∀ x y, T.K x y = C scalar * ∏ j, entry j (address x j) (address y j)
  zeros : ∀ j a b, a ≠ b → eval 1 (entry j a b) = 0

namespace Coordinates

variable (P : Coordinates T A)

def isolate (j : J) : Split T (A j) (∀ k : {k // k ≠ j}, A k.val) where
  l x := P.address x j
  r x k := P.address x k.val
  f a b := C P.scalar * P.entry j a b
  g a b := ∏ k : {k // k ≠ j}, P.entry k.val (a k) (b k)
  product x y := by
    rw [P.eqn,Fintype.prod_eq_mul_prod_subtype_ne _ j,mul_assoc]
  vanish_l a b h := by rw [eval_mul,P.zeros j _ _ h,mul_zero]
  vanish_r a b h := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [eval_prod]
    exact prod_eq_zero (mem_univ k) (P.zeros _ _ _ hk)

theorem address_injective : Function.Injective P.address := by
  intro x y he
  have h : eval 1 (T.K x y) = eval 1 (T.K x x) := by
    rw [P.eqn,P.eqn,he]
  by_contra hne
  rw [T.diag,T.diag,ite_eq_right hne,ite_eq_left rfl] at h
  exact zero_ne_one h

variable [Infinite 𝕜] [CharZero 𝕜]

theorem update (j : J) (x y : ι) :
    ∃ u, P.address u j = P.address y j ∧
      ∀ k, k ≠ j → P.address u k = P.address x k := by
  obtain ⟨u,hu,ho⟩ := (P.isolate j).recombine x y
  exact ⟨u,hu,fun k hk => congrFun ho ⟨k,hk⟩⟩

theorem full [Nonempty ι] (ha : ∀ j, Function.Surjective (fun x => P.address x j)) :
    Function.Bijective P.address := by
  refine ⟨P.address_injective,fun a => ?_⟩
  suffices h : ∀ S : Finset J, ∃ x, ∀ j ∈ S, P.address x j = a j by
    obtain ⟨x,hx⟩ := h univ
    exact ⟨x,funext fun j => hx j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ha j (a j)
    obtain ⟨u,hu,ho⟩ := P.update j x y
    refine ⟨u,fun k hk => ?_⟩
    rcases mem_insert.mp hk with h | h
    · subst k
      exact hu.trans hy
    rw [ho k (by rintro rfl; contradiction),hx k h]

end Coordinates

end PrefixChoice.Rigid
