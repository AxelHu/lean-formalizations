module
public import CommutingLifts.LieProportionsMixed

/-!
# Recovery of the point coefficients and the exact gradient criterion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Gaps

variable {R : Type*} [CommRing R]

/-- Extract the coefficients of -K(X-Y,Y)/(X-Y) before any evaluation. -/
def recover (n : ℕ) (c : ℕ → R) (t : ℕ) :=
  ∑ i ∈ range n, -c (i+1) * (-1)^(t+i) * (i.choose t : R)

theorem recover_apply {K : Type*} [Field K] (n : ℕ) (c : ℕ → K)
    (φ : K →+* R) : (φ ∘ recover n c) = recover n (φ ∘ c) := by
  ext t
  simp [recover, map_sum]

theorem points_recover (n : ℕ) (c : ℕ → R) (x y : R) :
    points n (recover n c) x y =
    ∑ i ∈ range n, -c (i+1) * (x-y)^i * y^(n-1-i) := by
  simp only [points, recover, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [sub_pow, mul_sum, sum_mul]
  symm
  refine (sum_congr (s₁ := range (i+1)) rfl (g := fun t =>
    -c (i+1) * (-1)^(t+i) * i.choose t * (x^t * y^(n-1-t))) ?_).trans
    (sum_subset (range_mono hi') ?_)
  · intro t ht
    have ht' := mem_range.mp ht
    rw [show n-1-t = i-t+(n-1-i) by omega, pow_add]
    ring
  · intro t _ ht
    rw [mem_range] at ht
    rw [Nat.choose_eq_zero_of_lt (show i < t by omega)]
    simp

theorem recover_augmentation (n : ℕ) (c : ℕ → R) (h : c 1 = 0) :
    ∑ t ∈ range n, recover n c t = 0 := by
  have e := points_recover n c 1 1
  have w : (∑ i ∈ range n, -c (i+1) * ((1:R)-1)^i * 1^(n-1-i)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    cases i with
    | zero => simp [h]
    | succ i => simp
  simpa [points] using e.trans w

theorem recover_edge (n : ℕ) (c : ℕ → R) (h : c 0 = 0) (x y : R) :
    (x-y) * points n (recover n c) x y = - form n c (x-y) y := by
  rw [points_recover, form, sum_range_succ', h, zero_mul, zero_mul, add_zero,
    mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ, show n-(i+1)=n-1-i by omega]
  ring

universe u
variable {K : Type u} [Field K] {n : ℕ} {c : ℕ → K}

/-- Existence of a *single* augmentation-zero point vector, representing
the given form by pair differences over all commutative K-algebras. -/
def Realized (n : ℕ) (c : ℕ → K) : Prop :=
  ∃ b : ℕ → K, (∑ i ∈ range n, b i) = 0 ∧
    ∀ {S : Type u} [CommRing S] (φ : K →+* S) (x y z : S),
      form n (φ ∘ c) (x-y) (y-z) = (x-y)*(y-z)*gradient n (φ ∘ b) x y z

open Polynomial

theorem Realized.closed (hr : Realized n c) (h₀ : c 0 = 0) (hn : c n = 0) :
    Cocycle.Closed n c := by
  obtain ⟨b,_,hb⟩ := hr
  apply to_closed h₀ hn
  exact obstruction (hb (C.comp C))

theorem realize (h₀ : c 0 = 0) (hn : c n = 0)
    (h : Cocycle.Closed n c) (h₁ : c 1 = 0) : Realized n c := by
  refine ⟨recover n c, recover_augmentation _ _ h₁, ?_⟩
  intro S _ φ x y z
  have hzero : (φ ∘ c) 0 = 0 := by simp [h₀]
  rw [recover_apply, identity, recover_edge _ _ hzero, recover_edge _ _ hzero,
    recover_edge _ _ hzero]
  exact (of_closed h₀ hn h φ).to_gap x y z

/-- The two pure powers and the two endpoints are absent. In characteristic
two there is also no middle term. -/
structure Fits (p n : ℕ) (c : ℕ → K) : Prop where
  first : c 0 = 0
  last : c n = 0
  linear : c 1 = 0
  penultimate : c (n-1) = 0
  symmetry : ∀ i, i ≤ n → c (n-i) = c i
  middle : p = 2 → c (n/2) = 0
  realized : Realized n c

open Cocycle

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem Fits.line {a : ℕ} (h : Fits p (p^(a+1)) c) :
    ∃ t : K, ∀ i, 0 < i → i < p^(a+1) → c i = t * divided K p a i :=
  (h.realized.closed h.first h.last).multiple

theorem generator_fits (hp : p ≠ 2) (a : ℕ) :
    Fits p (p^(a+1+1)) (divided K p (a+1)) := by
  have h₀ : divided K p (a+1) 0 = 0 := by
    rw [divided, Nat.choose_zero_right, Nat.div_eq_of_lt (Fact.out : Nat.Prime p).one_lt,
      Nat.cast_zero]
  have hn := divided_symm (K := K) (p := p) (a+1) 0 (Nat.zero_le _)
  rw [Nat.sub_zero, h₀] at hn
  exact ⟨h₀,hn,no_linear a,no_last a,divided_symm (a+1),fun e => (hp e).elim,
    realize h₀ hn (divided_closed _) (no_linear _)⟩

/-- The exact extra obstruction in the rank calculation, with polynomial
identities required even when the base field is finite. -/
theorem obstruction_iff (a : ℕ) :
    (∃ c : ℕ → K, Fits p (p^(a+1)) c ∧
      ∃ i, 0 < i ∧ i < p^(a+1) ∧ c i ≠ 0) ↔ p ≠ 2 ∧ 0 < a := by
  constructor
  · rintro ⟨c,h,i,hi,hu,hne⟩
    have hc := h.realized.closed h.first h.last
    constructor
    · intro he
      subst p
      exact hne (characteristic_two hc (h.middle rfl) i hi hu)
    · by_contra! he
      have hz : a = 0 := by omega
      rw [hz, zero_add, pow_one] at hc hu
      exact hne (prime_case hc h.linear i hi hu)
  · rintro ⟨hp,ha⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have pp : p.Prime := Fact.out
    exact ⟨_,generator_fits hp b,p^(b+1), Nat.pow_pos pp.pos,
      Nat.pow_lt_pow_right pp.one_lt (by omega),divided_ne _⟩

end Gaps

end LieProportions

end
end CommutingLifts
