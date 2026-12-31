module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Products in the scalar span of a noncommutative Jacobson radical
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

variable {E B : Type} [Ring E] [Ring B] (K : Type) [Field K] [Algebra K B]
    (φ : E →+* B)

/-- In the finite dimensional situation the endomorphism ring is directly finite.
The Jacobson criterion below works for left ideals and does not require commutativity. -/
theorem radical_of_nonunit [IsArtinianRing E] [IsLocalRing E] {x : E}
    (hx : ¬ IsUnit x) : x ∈ Ring.jacobson E := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have hu : IsUnit (1 - (-y) * x) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self ((-y) * x)).resolve_left
      (fun h => hx (isUnit_of_mul_isUnit_right h))
  rw [neg_mul,sub_neg_eq_add] at hu
  obtain ⟨z,hz⟩ := hu.exists_left_inv
  refine ⟨z,?_⟩
  rw [mul_add,mul_one,← mul_assoc,add_comm] at hz
  exact (Submodule.mem_bot E).mpr (sub_eq_zero.mpr hz)

def spread (I : Ideal E) : Submodule K B := Submodule.span K (φ '' (I : Set E))

theorem in_spread {I : Ideal E} {x : E} (hx : x ∈ I) : φ x ∈ spread K φ I :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem spread_mul {I J : Ideal E} {x y : B}
    (hx : x ∈ spread K φ I) (hy : y ∈ spread K φ J) : x * y ∈ spread K φ (I * J) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,hs,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t,ht,rfl⟩ := hb
      rw [← map_mul]
      exact in_spread K φ (Ideal.mul_mem_mul hs ht)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [add_mul]; exact Submodule.add_mem _ hb hc
  | smul r b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb

theorem spread_pow {I : Ideal E} {x : B} (hx : x ∈ spread K φ I) (n : ℕ) :
    x ^ n ∈ spread K φ (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,Submodule.pow_zero,Ideal.one_eq_top,← map_one φ]
    exact in_spread K φ (by simp)
  | succ n ih =>
    rw [pow_succ,Submodule.pow_succ]
    exact spread_mul K φ ih hx

theorem spread_zero : spread K φ 0 = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  have hz : a = 0 := (Submodule.mem_bot E).mp ha
  rw [hz,map_zero]
  exact Submodule.zero_mem _

theorem spread_nil [IsArtinianRing E] {x : B} (hx : x ∈ spread K φ (Ring.jacobson E)) :
    IsNilpotent x := by
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson E
  have h := spread_pow K φ hx n
  rw [hn,spread_zero] at h
  exact ⟨n,(Submodule.mem_bot K).mp h⟩

end
end CommutingLifts.LieVertices.AbsoluteSplit
