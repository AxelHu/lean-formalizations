module
public import TriplePrice.RightFactors
public import TriplePrice.BandTable

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {p r s N l h : ℕ} {z ξ ε : K} {c : ℝ} {P : K[X]}

def longInput (p r : ℕ) (z ε : K) (N l h : ℕ) :=
  bottom z N * (center z ε (p^r))^l * top z p (h*p^r)

def shortInput (ε : K) (j : ℕ) := ((X-1)*Polynomial.C ε⁻¹)^j

theorem window {e : ℕ} (he : 0 < e) (hc : 0 < c) (hc' : c ≤ A p) :
    ∃ r s, e = r+s+1 ∧ (r = 0 ∨ A p / (p:ℝ)^(s+1) < c) ∧ c ≤ A p / (p:ℝ)^s := by
  obtain ⟨i,hi,hl,hu⟩ := Bands.lower_index he hc hc'
  rw [Bands.cap,ite_eq_left hi] at hu
  refine ⟨e-(i+1),i,by omega,?_,hu⟩
  by_cases h : i+1 < e
  · rw [Bands.cap,ite_eq_left h] at hl
    exact Or.inr hl
  exact Or.inl (by omega)

theorem Bound.top (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) (hrs : 0 < r+s)
    (hξ : IsPrimitiveRoot ξ p) {a : ℕ}
    (h₀ : Bound w ξ (z^a) c 0 P) (hh : h < p^s) :
    Bound w ξ (z^a) c 0 (P * top z p (h*p^r)) := by
  have hz' := drop hp hz
  have hk : h*p^r < p^(r+s) := by
    rw [add_comm r s,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hh (pow_pos hp.pos _)
  have hs : r+s-1+1=r+s := by omega
  have hr : IsPrimitiveRoot (z^p) (p^(r+s-1+1)) := by rw [hs];exact hz'
  obtain ⟨hn,ht⟩ := evaluated hp hw hr (show h*p^r < p^(r+s-1+1) by rwa [hs]) a
  rw [show (z^p)^a=(z^a)^p by rw [← pow_mul,Nat.mul_comm,pow_mul]] at ht
  exact h₀.stride hξ.pow_eq_one (hξ.ne_one hp.one_lt) _ hn ht

theorem long_bound (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) (hrs : 0 < r+s) (hξ : IsPrimitiveRoot ξ p)
    (hε : ε ≠ 0) (he : w.v ε = c) (hc : 0 ≤ c)
    (hl : r = 0 ∨ A p / (p:ℝ)^(s+1) ≤ c) (hu : c ≤ A p / (p:ℝ)^s)
    (hN : N < p^r) (l : ℕ) (hh : h < p^s) (a : ℕ) :
    Bound w ξ (z^a) c 0 (longInput p r z ε N l h) := by
  have h₀ : w.v (ξ-1) = A p := by
    rw [switch w (hξ.ne_one hp.one_lt).symm]
    simpa using distance w hp hw (show IsPrimitiveRoot ξ (p^(0+1)) by simpa using hξ)
  have h₁ : c ≤ A p := hu.trans (div_le_self (levels_pos hp.two_le).1.le
    (one_le_pow₀ (by exact_mod_cast hp.one_le)))
  have h₂ : (scalarLevel w).ok (ξ-1) c := fun _ => h₁.trans_eq h₀.symm
  have hb := Bound.bottom hp hw hz hc hl hu h₂ (start w ξ (z^a) c) hN
  rw [one_mul] at hb
  have hm := Bound.power _ (fun _ H => Bound.center hp hw hz hc hl hu h₂ H hε he) hb l
  exact hm.top hp hw hz hrs hξ hh

theorem short_bound (hp : p.Prime) (hw : w.v p = 1) (hξ : IsPrimitiveRoot ξ p)
    (hε : ε ≠ 0) (he : w.v ε = c) (hc : 0 ≤ c) (hu : c ≤ A p) (j a : ℕ) :
    Bound w ξ (ξ^a) c 0 (shortInput ε j) := by
  have h₀ : w.v (ξ-1) = A p := by
    rw [switch w (hξ.ne_one hp.one_lt).symm]
    simpa using distance w hp hw (show IsPrimitiveRoot ξ (p^(0+1)) by simpa using hξ)
  let H := scalarLevel w
  have h₁ : H.ok (ξ-1) c := fun _ => hu.trans_eq h₀.symm
  have h₂ : H.ok (ξ^a) 0 := H.power_zero (H.near hc h₁) _
  have hs (R : K[X]) (hR : Bound w ξ (ξ^a) c 0 R) :
      Bound w ξ (ξ^a) c 0 (R*((X-1)*Polynomial.C ε⁻¹)) := by
    have h := hR.linear h₂ hc h₁ le_rfl (H.near_pow hc h₁ a)
    rw [map_one,zero_add] at h
    rw [← mul_assoc]
    exact h.normalize hε he
  simpa only [one_mul,shortInput] using Bound.power _ hs (start w ξ (ξ^a) c) j

end TriplePrice.Charged.Moments
