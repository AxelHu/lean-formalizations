module
public import TriplePrice.RootNormalizer

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {p r : ℕ} {t : ℝ}

theorem complete (hp : p.Prime) (ht : 0 ≤ t) :
    (levels hp (r+1) ht).total (p^(r+1)) =
      (p:ℝ)^(r+1)*t + r*((p:ℝ)-1)*(p:ℝ)^r*t := by
  let f (i : ℕ) := ((p^(r+1) / p^i : ℕ) : ℝ) * jump p t i
  change (∑ j : Fin (r+1), f j.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_range_succ']
  have hu : f 0 = (p:ℝ)^(r+1)*t := by simp [f,jump]
  have hi (j) (hj : j ∈ range r) : f (j+1) = ((p:ℝ)-1)*(p:ℝ)^r*t := by
    have h := mem_range.mp hj
    have he : p^(r+1) = p^(j+1)*p^(r-j) := by
      rw [← pow_add, show j+1+(r-j)=r+1 by omega]
    have hx : (p:ℝ)^(r-j)*(p:ℝ)^j = (p:ℝ)^r := by
      rw [← pow_add, Nat.sub_add_cancel h.le]
    unfold f
    rw [Nat.div_eq_of_eq_mul_right (pow_pos hp.pos _) he, Nat.cast_pow,
      jump, pow_succ, ← hx]
    ring
  rw [hu, sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul]
  ring

theorem before_complete (hp : p.Prime) (ht : 0 ≤ t) (hr : 0 < r) :
    (levels hp r ht).total (p^r-1) =
      r*((p:ℝ)-1)*(p:ℝ)^(r-1)*t := by
  let L := levels hp r ht
  have he : L.total (p^r) = L.total (p^r-1) + L.cap := by
    have hd : p^r-1+1 = p^r := Nat.sub_add_cancel (pow_pos hp.pos _)
    have he' := sum_range_succ (fun j => L.cost 0 (j+1)) (p^r-1)
    rw [hd,floor_sum,floor_sum] at he'
    have hcost : L.cost 0 (p^r) = L.cap := by
      apply sum_congr rfl
      intro i _
      have hmod : L.n i ∣ p^r := Nat.pow_dvd_pow _ i.isLt.le
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hmod, ite_eq_left rfl]
    rw [he',hcost]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  unfold L at he
  rw [complete,cap hp ht (by omega),Nat.succ_sub_one,pow_succ] at he
  rw [Nat.cast_succ,Nat.succ_sub_one]
  linarith

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K} {z : K}

/-- Product of all nonexceptional constant factors. -/
def factor (z : K) (g : ℕ) := ∏ i ∈ range (g-1), (1-z^(i+1))

theorem factor_value (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r) (s : ℕ)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) :
    factor z (p^r) ≠ 0 ∧ w.v (factor z (p^r)) = r/(p:ℝ)^(s+1) := by
  have hle : r ≤ r+s+1 := by omega
  have ht : 0 ≤ w.v (1-z) := by
    rw [distance w hp hw hz]
    exact div_nonneg (levels_pos hp.two_le).1.le (by positivity)
  have hn (i) (hi : i ∈ range (p^r-1)) : 1-z^(i+1) ≠ 0 := by
    have h := mem_range.mp hi
    exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega)
      ((show i+1 < p^r by omega).trans_le (Nat.pow_le_pow_right hp.pos hle))).symm
  have h₀ := prod_ne_zero_iff.mpr hn
  refine ⟨h₀,?_⟩
  unfold factor
  rw [w.product _ _ h₀]
  have hterm (i) (hi : i ∈ range (p^r-1)) := single hp hw hz hle ht
    (show 0 < i+1 by omega) (show i+1 < p^r by have := mem_range.mp hi;omega)
  rw [sum_congr rfl hterm, floor_sum, before_complete hp ht hr, distance w hp hw hz]
  have he : (p:ℝ)^(r+s) = (p:ℝ)^(r-1)*(p:ℝ)^(s+1) := by
    rw [← pow_add, show r-1+(s+1)=r+s by omega]
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith [p_real hp.two_le]
  have h₂ := (p_pos hp.two_le).ne'
  rw [he, A]
  field_simp

end TriplePrice.Charged.Roots
