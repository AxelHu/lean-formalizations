module
public import TriplePrice.ChargedEvaluation

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {p r s a N : ℕ} {z ξ ε : K} {c : ℝ} {P : K[X]}

def bottom (z : K) (N : ℕ) :=
  poly z 1 N * Polynomial.C (newton z N (z^N))⁻¹

def center (z ε : K) (g : ℕ) :=
  poly z 1 g * Polynomial.C (ε * Roots.factor z g)⁻¹

def top (z : K) (p N : ℕ) :=
  poly (z^p) p N * Polynomial.C (newton (z^p) N ((z^p)^N))⁻¹

theorem Bound.bottom (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+s+1)))
    (hc : 0 ≤ c) (hl : r = 0 ∨ A p / (p:ℝ)^(s+1) ≤ c) (hu : c ≤ A p / (p:ℝ)^s)
    (hξ : (scalarLevel w).ok (ξ-1) c)
    (h : Bound w ξ (z^a) c 0 P) (hN : N < p^r) :
    Bound w ξ (z^a) c 0 (P * bottom z N) := by
  let k := a%(p^r)
  let ht := nonnegative hp hw hz
  let L := levels hp r ht
  obtain ⟨hcap,_,hd⟩ := charges_at hp hw hz hc hl hu a
  have hy : (scalarLevel w).ok (z^a) 0 := (scalarLevel w).power_zero
    (fun _ => (unit w (pow_pos hp.pos _) hz).ge) a
  have hs := h.factors hy hc hξ N (fun i => L.cost i k)
    (fun i _ => (L.top i k).trans hcap) (fun i hi => hd i (hi.trans hN))
  obtain ⟨hn,he⟩ := denominator hp hw hz (by omega) ht hN
  rw [Moments.bottom,← mul_assoc]
  apply Bound.normalize (t := L.total N) _ hn he
  intro i
  exact (scalarLevel w).mono (hs i) (by linarith [L.lower N k])

theorem Bound.center (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+s+1)))
    (hc : 0 ≤ c) (hl : r = 0 ∨ A p / (p:ℝ)^(s+1) ≤ c) (hu : c ≤ A p / (p:ℝ)^s)
    (hξ : (scalarLevel w).ok (ξ-1) c)
    (h : Bound w ξ (z^a) c 0 P) (hε : ε ≠ 0) (he : w.v ε = c) :
    Bound w ξ (z^a) c 0 (P * center z ε (p^r)) := by
  let k := a%(p^r)
  let ht := nonnegative hp hw hz
  let L := levels hp r ht
  let d (i : ℕ) := L.cost i k + if i = k then c-L.cap else 0
  obtain ⟨hcap,hk,hd⟩ := charges_at hp hw hz hc hl hu a
  have hlift (i) (hi : i < p^r) : d i ≤ c ∧ (scalarLevel w).ok (z^a-z^i) (d i) := by
    by_cases hi' : i=k
    · subst i
      have he' : d k = c := by simp [d, Layers.cost, Layers.cap]
      rw [he']
      exact ⟨le_rfl,hk⟩
    rw [show d i = L.cost i k by simp [d,hi']]
    exact ⟨(L.top i k).trans hcap,hd i hi⟩
  have hy : (scalarLevel w).ok (z^a) 0 := (scalarLevel w).power_zero
    (fun _ => (unit w (pow_pos hp.pos _) hz).ge) a
  have hs := h.factors hy hc hξ (p^r) d (fun i hi => (hlift i hi).1)
    (fun i hi => (hlift i hi).2)
  obtain ⟨hn,hv⟩ := remainder hp hw hz (by omega : r ≤ r+s+1) ht
  have hgain : L.total (p^r-1)+c ≤ ∑ i ∈ range (p^r), d i :=
    saved L (Nat.mod_lt a (pow_pos hp.pos r)) (fun i => Nat.pow_dvd_pow _ i.isLt.le) c
  rw [Moments.center,← mul_assoc]
  apply Bound.normalize (t := L.total (p^r-1)+c) _ (mul_ne_zero hε hn)
  · rw [w.mul hε hn, hv, he, add_comm]
  intro i
  exact (scalarLevel w).mono (hs i) (by linarith)

end TriplePrice.Charged.Moments
