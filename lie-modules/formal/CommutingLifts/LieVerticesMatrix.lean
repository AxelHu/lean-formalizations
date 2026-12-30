module
public import CommutingLifts.LieVerticesMoving
public import Mathlib.Data.Matrix.Basis

/-!
# Fixed-coordinate matrices compute the algebra Brauer quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

namespace FixedMatrix

variable {p : ℕ} [Fact p.Prime] {G X K : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring K] [CharP K p] {P : Subgroup G} [MulAction P X]
    [MulSemiringAction G (Matrix X X K)]

def Permutes (P : Subgroup G) (X K : Type) [Ring K] [Fintype X] [DecidableEq X]
    [MulAction P X] [MulSemiringAction G (Matrix X X K)] : Prop :=
  ∀ (g : P) (m : Matrix X X K) (i j : X), (g • m) (g • i) (g • j) = m i j

variable (hp : IsPGroup p P) (h : Permutes P X K)

include h in
omit [Fact p.Prime] [CharP K p] in
theorem perm_entry (m : invariantRing P (Matrix X X K)) (g : P) (i j : X) :
    m.val (g • i) (g • j) = m.val i j := by
  rw [← h g m.val i j, invariant]

include hp h in
theorem multiply (m n : invariantRing P (Matrix X X K)) (i j : fixedPoints P X) :
    (m.val*n.val) i.val j.val = ∑ z : fixedPoints P X, m.val i.val z.val * n.val z.val j.val := by
  rw [Matrix.mul_apply]
  apply Moving.sum_fixed hp (fun z => m.val i.val z * n.val z j.val)
  intro g x
  have hm := perm_entry h m g i.val x
  have hn := perm_entry h n g x j.val
  rw [i.property g] at hm
  rw [j.property g] at hn
  rw [hm, hn]

def cut (hp : IsPGroup p P) (h : Permutes P X K) :
    invariantRing P (Matrix X X K) →+* Matrix (fixedPoints P X) (fixedPoints P X) K where
  toFun m := m.val.submatrix Subtype.val Subtype.val
  map_one' := by
    ext i j
    change (1 : Matrix X X K) i.val j.val = _
    simp only [Matrix.one_apply, Subtype.val_inj]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' m n := by
    ext i j
    rw [Matrix.mul_apply]
    exact multiply hp h m n i j

include hp h in
theorem kills {m : invariantRing P (Matrix X X K)} (hm : Small P m.val) :
    cut hp h m = 0 := by
  obtain ⟨Y, fY, aY, f, hf, h0, he⟩ := hm
  ext i j
  change m.val i.val j.val = 0
  rw [← he, Matrix.sum_apply]
  have hsum := Moving.sum_fixed hp (fun y => f y i.val j.val) (by
    intro g y
    rw [hf, ← h g (f y) i.val j.val, i.property g, j.property g])
  rw [hsum]
  apply sum_eq_zero
  intro y _
  rw [h0 _ y.property]
  rfl

variable [Fintype G]

include hp h in
theorem kernel {m : invariantRing P (Matrix X X K)} (hm : cut hp h m = 0) :
    Small P m.val := by
  let f : X × X → Matrix X X K := fun a => Matrix.single a.1 a.2 (m.val a.1 a.2)
  have he : ∑ a, f a = m.val := by
    rw [Fintype.sum_prod_type]
    exact (Matrix.matrix_eq_sum_single _).symm
  rw [← he]
  apply small_of_family
  · intro g a
    ext i j
    obtain ⟨u, rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 i
    obtain ⟨v, rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 j
    rw [h g]
    change Matrix.single (g • a.1) (g • a.2) (m.val (g • a.1) (g • a.2)) _ _ =
      Matrix.single a.1 a.2 (m.val a.1 a.2) _ _
    have hi (u v : X) : g • u = g • v ↔ u = v :=
      (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).1.eq_iff
    simp only [Matrix.single_apply, hi, perm_entry h]
  · intro a ha
    let i : fixedPoints P X := ⟨a.1, fun g => congrArg Prod.fst (ha g)⟩
    let j : fixedPoints P X := ⟨a.2, fun g => congrArg Prod.snd (ha g)⟩
    have hz : m.val a.1 a.2 = 0 := congrArg (fun r => r i j) hm
    simp [f, hz]

omit [Fintype G] in
include hp h in
theorem onto : Function.Surjective (cut hp h) := by
  intro u
  let m : Matrix X X K := Matrix.of fun i j =>
    if hi : i ∈ fixedPoints P X then
      if hj : j ∈ fixedPoints P X then u ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  have he (g : P) (x : X) : g • x ∈ fixedPoints P X ↔ x ∈ fixedPoints P X := by
    constructor
    · intro hx
      have hv : x = g • x := (inv_smul_smul g x).symm.trans (hx g⁻¹)
      exact hv.symm ▸ hx
    · intro hx
      rwa [hx g]
  have hf : m ∈ invariantRing P (Matrix X X K) := by
    intro g
    ext i j
    obtain ⟨a, rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 i
    obtain ⟨b, rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 j
    rw [h g]
    change m a b = m (g • a) (g • b)
    by_cases ha : a ∈ fixedPoints P X
    · rw [ha g]
      by_cases hb : b ∈ fixedPoints P X
      · rw [hb g]
      · simp only [m, Matrix.of_apply, dite_eq_left ha, dite_eq_right hb,
          dite_eq_right (mt (he g b).mp hb)]
    · simp only [m, Matrix.of_apply, dite_eq_right ha, dite_eq_right (mt (he g a).mp ha)]
  refine ⟨⟨m, hf⟩, ?_⟩
  ext i j
  change m i.val j.val = _
  simp only [m, Matrix.of_apply, dite_eq_left i.property, dite_eq_left j.property]

theorem trace_ideal (hp : IsPGroup p P) (h : Permutes P X K) :
    properTraces P (Matrix X X K) = (cut hp h).ker := by
  ext m
  exact ⟨kills hp h, kernel hp h⟩

def comparison (hp : IsPGroup p P) (h : Permutes P X K) :
    Brauer P (Matrix X X K) ≃+* Matrix (fixedPoints P X) (fixedPoints P X) K :=
  (Ideal.quotEquivOfEq (trace_ideal hp h)).trans (RingHom.quotientKerEquivOfSurjective (onto hp h))

theorem comparison_br (hp : IsPGroup p P) (h : Permutes P X K)
    (m : invariantRing P (Matrix X X K)) (i j : fixedPoints P X) :
    comparison hp h (br P m) i j = m.val i.val j.val := rfl

end FixedMatrix

end LieVertices

end
end CommutingLifts
