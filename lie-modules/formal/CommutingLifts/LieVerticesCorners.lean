module
public import CommutingLifts.LieVerticesFitting
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Primitive corners of rings with stable powers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

variable {A B : Type*} [Ring A] [Ring B]

/-- Membership in the two-sided corner cut out by an idempotent. -/
def Inside (e x : A) : Prop := e * x = x ∧ x * e = x

/-- A projector with no proper nonzero subprojector. -/
structure Primitive (e : A) : Prop where
  nonzero : e ≠ 0
  idem : IsIdempotentElem e
  minimal : ∀ x, Inside e x → IsIdempotentElem x → x ≠ 0 → x = e

/-- Isomorphism of the corresponding retracts. -/
def Same (e f : A) : Prop := ∃ x y : A, x * y = e ∧ y * x = f

theorem Inside.map {e x : A} (h : Inside e x) (b : A →+* B) :
    Inside (b e) (b x) :=
  ⟨by rw [← map_mul, h.1], by rw [← map_mul, h.2]⟩

theorem Inside.power {e x : A} (h : Inside e x) (m : ℕ) :
    Inside e (x ^ (m + 1)) := by
  constructor
  · rw [pow_succ', ← mul_assoc, h.1]
  · rw [pow_succ, mul_assoc, h.2]

theorem Inside.sandwich {e : A} (h : IsIdempotentElem e) (x : A) :
    Inside e (e * x * e) := by
  exact ⟨by rw [← mul_assoc, ← mul_assoc, h.eq], by rw [mul_assoc, h.eq]⟩

theorem Inside.restrict {e f x : A} (h : Inside e f) (hx : Inside f x) :
    Inside e x := by
  constructor
  · calc
      _ = e * (f * x) := by rw [hx.1]
      _ = x := by rw [← mul_assoc, h.1, hx.1]
  · calc
      _ = x * f * e := by rw [hx.2]
      _ = x := by rw [mul_assoc, h.2, hx.2]

theorem Same.map {e f : A} (h : Same e f) (b : A →+* B) : Same (b e) (b f) := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨b x, b y, (map_mul b _ _).symm, (map_mul b _ _).symm⟩

theorem idempotent_power [Finite A] (x : A) :
    ∃ m : ℕ, IsIdempotentElem (x ^ (m + 1)) := by
  obtain ⟨a, b, hab, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => x ^ i) (fun _ => Set.mem_univ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  change x ^ a = x ^ (a + k + 1) at h
  have hstep : x ^ a * x ^ (k + 1) = x ^ a := by
    rw [← pow_add, ← Nat.add_assoc]
    exact h.symm
  have hp (r : ℕ) : x ^ a * x ^ ((k + 1) * r) = x ^ a := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hstep]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show a ≤ (k+1)*(a+1) by
    rw [Nat.succ_mul]; omega)
  refine ⟨(k+1)*(a+1)-1, ?_⟩
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  change x ^ ((k+1)*(a+1)) * x ^ ((k+1)*(a+1)) = x ^ ((k+1)*(a+1))
  calc
    _ = x ^ s * (x ^ a * x ^ ((k+1)*(a+1))) := by
      rw [← mul_assoc, ← pow_add _ s a, Nat.add_comm s, ← hs]
    _ = _ := by rw [hp, ← pow_add, Nat.add_comm s, ← hs]

theorem Primitive.rigid [Finite A] {e x : A} (he : Primitive e) (h : Inside e x)
    (b : A →+* B) (hb : IsIdempotentElem (b x)) (hne : b x ≠ 0) :
    ∃ m : ℕ, x ^ (m + 1) = e := by
  obtain ⟨m, hm⟩ := idempotent_power x
  refine ⟨m, he.minimal _ (h.power m) hm ?_⟩
  intro heq
  apply hne
  calc
    _ = b (x ^ (m + 1)) := by rw [map_pow, hb.pow_succ_eq]
    _ = 0 := by rw [heq, map_zero]

instance (priority := low) stable_finite [Finite A] : StablePowers A where
  obtain_inverse x := by
    obtain ⟨m, hm⟩ := idempotent_power x
    refine ⟨m, x^(m+1), ?_⟩
    have h : x^(m+1) * x^(m+1) * x^(m+1) = x^(m+1) := by rw [hm.eq, hm.eq]
    exact ⟨h, h, h⟩

theorem Primitive.alternative [StablePowers A] {e x : A} (he : Primitive e)
    (h : Inside e x) : (∃ m : ℕ, x^(m+1) = 0) ∨ ∃ v : A, v * x = e := by
  obtain ⟨m, y, hy⟩ := StablePowers.obtain_inverse x
  by_cases hz : y * x^(m+1) = 0
  · left
    exact ⟨m, by simpa only [hz, zero_mul] using hy.left.symm⟩
  · have hi : Inside e (y * x^(m+1)) := by
      constructor
      · rw [hy.match_left hy, ← mul_assoc, (h.power m).1]
      · rw [mul_assoc, (h.power m).2]
    right
    exact ⟨y * x^m, by rw [mul_assoc, ← pow_succ]; exact he.minimal _ hi hy.projector hz⟩

theorem Primitive.inverse_of_image [StablePowers A] {e x : A} (he : Primitive e)
    (h : Inside e x) (b : A →+* B) (hb : IsIdempotentElem (b x)) (hne : b x ≠ 0) :
    ∃ v : A, v * x = e := by
  rcases he.alternative h with ⟨n, hn⟩ | hi
  · apply False.elim
    apply hne
    rw [← hb.pow_succ_eq n, ← map_pow, hn, map_zero]
  · exact hi

/-- A map to another algebra detects every projector in a chosen corner
as long as the sandwich lifts. -/
theorem Primitive.corner_image [StablePowers A] {e : A} (he : Primitive e) (b : A →+* B)
    {z : B} (hz : Inside (b e) z) (hi : IsIdempotentElem z)
    (hne : z ≠ 0) {x : A} (hx : b x = z) : z = b e := by
  have hx' : b (e * x * e) = z := by rw [map_mul, map_mul, hx, hz.1, hz.2]
  obtain ⟨v, hv⟩ := he.inverse_of_image (Inside.sandwich he.idem x) b
    (by rwa [hx']) (by rwa [hx'])
  have heq : b v * z = b e := by rw [← hx', ← map_mul, hv]
  calc
    z = b e * z := hz.1.symm
    _ = b e := by rw [← heq, mul_assoc, hi.eq]

theorem Primitive.image [StablePowers A] {e : A} (he : Primitive e) (b : A →+* B)
    (h : b e ≠ 0) (lift : ∀ z : B, Inside (b e) z → ∃ x, b x = z) : Primitive (b e) := by
  refine ⟨h, ?_, ?_⟩
  · show b e * b e = b e
    rw [← map_mul, he.idem.eq]
  · intro z hz hzi hzn
    obtain ⟨x, hx⟩ := lift z hz
    exact he.corner_image b hz hzi hzn hx

theorem sandwiched_mul {e f x y : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hxy : x * y = e) (hyx : y * x = f) :
    e * x * f * (f * y * e) = e := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (e * x) f f, hf.eq, ← hyx]
  simp only [← mul_assoc]
  rw [mul_assoc e x y, hxy, he.eq, mul_assoc e x y, hxy, he.eq, he.eq]

theorem powers_switch (x y : A) (m : ℕ) :
    y * (x * y) ^ m * x = (y * x) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (x * y), ← mul_assoc y, ← mul_assoc, mul_assoc _ y,
      ih, ← pow_succ]

theorem Primitive.lift_same [StablePowers A] {e f : A}
    (he : Primitive e) (hf : Primitive f) (b : A →+* B)
    (hn : b e ≠ 0) (_hn' : b f ≠ 0)
    (lift : ∀ z, ∃ x, b x = b e * z * b f)
    (lift' : ∀ z, ∃ y, b y = b f * z * b e)
    (h : Same (b e) (b f)) : Same e f := by
  obtain ⟨u, v, huv, hvu⟩ := h
  have bei : IsIdempotentElem (b e) := by
    show b e * b e = b e
    rw [← map_mul, he.idem.eq]
  have bfi : IsIdempotentElem (b f) := by
    show b f * b f = b f
    rw [← map_mul, hf.idem.eq]
  obtain ⟨x₀, hx₀⟩ := lift u
  obtain ⟨y₀, hy₀⟩ := lift' v
  let x := e * x₀ * f
  let y := f * y₀ * e
  have hx : b x = b e * u * b f := by
    unfold x
    rw [map_mul, map_mul, hx₀, ← mul_assoc, ← mul_assoc, bei.eq, mul_assoc, bfi.eq]
  have hy : b y = b f * v * b e := by
    unfold y
    rw [map_mul, map_mul, hy₀, ← mul_assoc, ← mul_assoc, bfi.eq, mul_assoc, bei.eq]
  have hxy : b (x * y) = b e := by
    rw [map_mul, hx, hy]
    exact sandwiched_mul bei bfi huv hvu
  have hi : Inside e (x * y) := by
    unfold x y
    constructor
    · simp only [← mul_assoc, he.idem.eq]
    · simp only [mul_assoc, he.idem.eq]
  obtain ⟨v', hv'⟩ := he.inverse_of_image hi b (by rwa [hxy]) (by rwa [hxy])
  let u' := e * v' * x
  have hi' : u' * y = e := by
    unfold u'
    rw [mul_assoc, mul_assoc, hv', he.idem.eq]
  have hy' : y * e = y := by unfold y; rw [mul_assoc, he.idem.eq]
  have hj : Inside f (y * u') := by
    constructor
    · unfold y
      simp only [← mul_assoc, hf.idem.eq]
    · unfold u' x
      simp only [mul_assoc, hf.idem.eq]
  have hp : IsIdempotentElem (y * u') := by
    show y * u' * (y * u') = y * u'
    rw [← mul_assoc, mul_assoc y u' y, hi', hy']
  have hnz : y * u' ≠ 0 := by
    intro h0
    apply he.nonzero
    calc
      _ = u' * (y * u') * y := by rw [← mul_assoc u' y u', hi', mul_assoc e u' y, hi', he.idem.eq]
      _ = _ := by rw [h0, mul_zero, zero_mul]
  exact ⟨u', y, hi', hf.minimal _ hj hp hnz⟩

end LieVertices

end
end CommutingLifts
