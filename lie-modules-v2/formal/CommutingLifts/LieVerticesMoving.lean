module
public import CommutingLifts.LieVerticesMixed
public import Mathlib.Algebra.CharP.Basic

/-!
# Moving orbits and equivariant families indexed by a subgroup set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

namespace Moving

variable {p : ℕ} [Fact p.Prime] {H X K : Type} [Group H] [Fintype X] [MulAction H X]
    [Ring K] [CharP K p]

@[instance_reducible] def subAction {T : X → Prop} (ht : ∀ (h : H) x, T x → T (h • x)) :
    MulAction H (Subtype T) where
  smul h x := ⟨h • x.val, ht h _ x.property⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

theorem no_fixed_sum (hp : IsPGroup p H) (h0 : ∀ x : X, x ∉ fixedPoints H X)
    (f : X → K) (hf : ∀ (g : H) x, f (g • x) = f x) : ∑ x, f x = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
    (g := f) (fun i hi => mem_image_of_mem _ hi)]
  apply sum_eq_zero
  intro a _
  have hz : p ∣ (univ.filter (fun x => f x = a)).card := by
    let Y := ↥(univ.filter (fun x => f x = a))
    let _ : MulAction H Y := subAction (T := fun x => x ∈ univ.filter (fun x => f x = a))
      (by intro g x hx; simpa only [mem_filter, hf g, mem_univ, true_and] using hx)
    by_contra hne
    obtain ⟨y, hy⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card Y (by
      simpa only [Y, Nat.card_eq_fintype_card, Fintype.card_coe] using hne)
    exact h0 y.val (fun g => congrArg Subtype.val (hy g))
  calc
    _ = ∑ _ ∈ univ.filter (fun x => f x = a), a :=
      sum_congr rfl fun i hi => (mem_filter.mp hi).2
    _ = 0 := by rw [sum_const, nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).mpr hz, zero_mul]

theorem sum_fixed (hp : IsPGroup p H)
    (f : X → K) (hf : ∀ (g : H) x, f (g • x) = f x) :
    ∑ x, f x = ∑ x : fixedPoints H X, f x.val := by
  let Y := {x : X // x ∉ fixedPoints H X}
  let _ : MulAction H Y := subAction (T := fun x => x ∉ fixedPoints H X) (by
    intro g x hx h
    have he : x = g • x := (inv_smul_smul g x).symm.trans (h g⁻¹)
    exact hx (he.symm ▸ h))
  have hz : ∑ y : Y, f y.val = 0 := no_fixed_sum hp
    (fun x h => x.property (fun g => congrArg Subtype.val (h g))) _
    (fun g x => hf g x.val)
  have ht := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ fixedPoints H X) f
  exact ht.symm.trans (by rw [hz, add_zero])

end Moving

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {P : Subgroup G} {X : Type} [Fintype X] [MulAction P X]

/-- Embed any finite P-set in a finite G-set. No extension of the basis action
to the whole group is needed. -/
theorem small_of_family {f : X → A} (hf : Family P f)
    (h0 : ∀ x ∈ fixedPoints P X, f x = 0) : Small P (∑ x, f x) := by
  let Y := G → Option X
  let _ : MulAction G Y := {
    smul g y := fun b => y (b*g)
    one_smul y := by change (fun b => y (b*1)) = y; simp
    mul_smul g h y := by
      change (fun b => y (b*(g*h))) = (fun b => y (b*g*h))
      simp only [mul_assoc] }
  let e : X → Y := fun x g => if h : g ∈ P then some ((⟨g,h⟩ : P) • x) else none
  have eh (g : P) (x : X) : e (g • x) = g • e x := by
    funext b
    change e (g • x) b = e x (b*g.val)
    dsimp [e]
    by_cases hb : b ∈ P
    · rw [dite_eq_left hb, dite_eq_left (P.mul_mem hb g.property), ← mul_smul]
      rfl
    · rw [dite_eq_right hb, dite_eq_right (fun h => hb (by
        simpa using P.mul_mem h (P.inv_mem g.property)))]
  have ej : Function.Injective e := by
    intro x y h
    have hv := congrFun h 1
    simpa only [e, dite_eq_left P.one_mem, show (⟨1, P.one_mem⟩ : P) = 1 from rfl,
      one_smul, Option.some.injEq] using hv
  let F := fun y : Y => ∑ x, if e x = y then f x else 0
  refine ⟨Y, inferInstance, inferInstance, F, ?_, ?_, ?_⟩
  · intro g y
    unfold F
    rw [← Equiv.sum_comp (toPerm (β := X) g) (fun i => if e i = g • y then f i else 0),
      Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    change (if e (g • i) = g • y then f (g • i) else 0) = _
    have hi : g • e i = g • y ↔ e i = y :=
      ⟨fun h => by simpa only [inv_smul_smul] using congrArg (fun z : Y => g⁻¹ • z) h,
        fun h => congrArg (g • ·) h⟩
    rw [eh, hf g i]
    by_cases h : e i = y
    · rw [ite_eq_left (hi.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hi.mp h), ite_eq_right h, smul_zero]
  · intro y hy
    apply sum_eq_zero
    intro x _
    split
    · next h =>
      apply h0
      intro g
      exact ej ((eh g x).trans (by rw [h, hy g]))
    · rfl
  · unfold F
    rw [sum_comm]
    simp

end LieVertices

end
end CommutingLifts
