module
public import TriplePrice.MomentStep

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] {w : Profile.Value K} {ξ : K} {i p : ℕ}

theorem diagonal (ξ : K) (i : ℕ) :
    moment ξ (i+1) (i+1) = ξ^i*q ξ (i+1)*moment ξ i i := by
  have hz : moment ξ (i+1) i = 0 := by
    rw [moment, prod_range_succ, sub_self,mul_zero]
  rw [translate,hz,mul_zero,zero_add]

theorem q_unit (w : Profile.Value K) (hp : p.Prime) (hξ : IsPrimitiveRoot ξ p)
    (hi : 0 < i) (ht : i < p) : q ξ i ≠ 0 ∧ w.v (q ξ i) = 0 := by
  have h₁ := hξ.ne_one hp.one_lt
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi ht)).symm
  have hr := hξ.pow_of_coprime i hc
  have h₂ := hr.ne_one hp.one_lt
  have e : q ξ i*(ξ-1) = ξ^i-1 := geom_sum_mul ξ i
  have hn := left_ne_zero_of_mul (show q ξ i*(ξ-1) ≠ 0 by rw [e];exact sub_ne_zero.mpr h₂)
  refine ⟨hn,?_⟩
  have h := w.mul hn (sub_ne_zero.mpr h₁)
  rw [e,switch w h₂.symm,switch w h₁.symm] at h
  linarith [power_le w hp.one_lt hξ hr,power_le w hp.one_lt hr hξ]

theorem diagonal_unit (w : Profile.Value K) (hp : p.Prime) (hξ : IsPrimitiveRoot ξ p)
    (hi : i < p) : moment ξ i i ≠ 0 ∧ w.v (moment ξ i i) = 0 := by
  induction i with
  | zero => simp [moment,w.one]
  | succ i ih =>
    obtain ⟨hn,hv⟩ := ih (by omega)
    obtain ⟨hq,he⟩ := q_unit w hp hξ (Nat.succ_pos i) hi
    have h₀ := hξ.ne_zero hp.ne_zero
    have ht := mul_ne_zero (pow_ne_zero i h₀) hq
    rw [diagonal]
    refine ⟨mul_ne_zero ht hn,?_⟩
    rw [w.mul ht hn,w.mul (pow_ne_zero i h₀) hq, Roots.power w h₀,
      Roots.unit w hp.pos hξ, hv, he, mul_zero,add_zero,add_zero]

/-- The coefficient of the normalized right-hand transform before
reducing its degree-i channel in the residue field. -/
def entry (ξ y ε : K) (P : K[X]) (i : ℕ) :=
  ε^i * read y P (moment ξ i) / moment ξ i i

theorem entry_formula (ξ y ε : K) (P : K[X]) (i : ℕ) :
    entry ξ y ε P i = ε^i * ∑ n ∈ P.support,
      P.coeff n*y^n*(moment ξ i n / moment ξ i i) := by
  rw [entry,formula,mul_div_assoc,Finset.sum_div]
  simp only [mul_div_assoc]

theorem Bound.integral {y ε : K} {P : K[X]} {c : ℝ}
    (hp : p.Prime) (hξ : IsPrimitiveRoot ξ p) (hc : (scalarLevel w).ok ε c)
    (h : Bound w ξ y c 0 P) (hi : i < p) : (scalarLevel w).ok (entry ξ y ε P i) 0 := by
  obtain ⟨hn,hv⟩ := diagonal_unit w hp hξ hi
  have hd : (scalarLevel w).ok (moment ξ i i)⁻¹ 0 := by intro _;rw [inverse w hn,hv,neg_zero]
  rw [entry,div_eq_mul_inv]
  exact (scalarLevel w).product ((scalarLevel w).times
    ((scalarLevel w).power hc i) (h i) (by linarith)) hd

end TriplePrice.Charged.Moments
