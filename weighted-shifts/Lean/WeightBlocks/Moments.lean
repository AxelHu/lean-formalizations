module
public import WeightBlocks.Deadline

/-!
# The interval estimate for an actual iid pool
-/

@[expose] public section
namespace WeightBlocks.Deadline
noncomputable section
open Real Finset Pool

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq C]
variable {p f a : F → ℝ} {h g : ℝ}

def pick (i : C) (f : F → ℝ) (j : C) (z : F) := if j = i then f z else 1

theorem tilted (p : F → ℝ) (v : C → F → ℝ) :
    (∑ x : C → F, mass p x * ∏ j, v j (x j)) =
      ∏ j, ∑ z, p z * v j z := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => (prod_mul_distrib).symm

omit [Fintype F] in
theorem picked (i : C) (f : F → ℝ) (x : C → F) :
    ∏ j, pick i f j (x j) = f (x i) := by
  simp [pick]

theorem one (hp : ∑ z, p z = 1) (i : C) (f : F → ℝ) :
    ∑ x : C → F, mass p x * f (x i) = ∑ z, p z * f z := by
  have ht := tilted p (pick i f)
  simp only [picked] at ht
  rw [ht]
  rw [prod_eq_single i]
  · simp [pick]
  · intro j _ hj
    simpa [pick,hj] using hp
  · simp

theorem pair (hp : ∑ z, p z = 1) (hf : ∑ z, p z * f z = 1)
    {i j : C} (hne : i ≠ j) :
    ∑ x : C → F, mass p x * (f (x i) * f (x j)) = 1 := by
  have ht := tilted p (fun u z => pick i f u z * pick j f u z)
  simp only [prod_mul_distrib, picked] at ht
  rw [ht]
  refine prod_eq_one fun u _ => ?_
  by_cases h : u = i
  · subst u
    simpa [pick,hne] using hf
  by_cases h' : u = j
  · subst u
    simpa [pick,h] using hf
  simpa [pick,h,h'] using hp

theorem estimate (hp : ∑ z, p z = 1) (hf : ∑ z, p z * f z = 1)
    {b : ℝ} (hs : ∑ z, p z * f z ^ 2 ≤ b) :
    ∑ x : C → F, mass p x * (∑ i, f (x i))^2 ≤
      (Fintype.card C:ℝ)^2 + b * Fintype.card C := by
  have hb (i j : C) :
      ∑ x : C → F, mass p x * (f (x i)*f (x j)) ≤ 1 + if i = j then b else 0 := by
    split
    · rename_i h
      subst j
      simp only [← sq]
      rw [one hp i (fun z => f z ^ 2)]
      linarith
    · rename_i h
      rw [pair hp hf h,add_zero]
  calc
    _ = ∑ i : C, ∑ j : C, ∑ x : C → F, mass p x * (f (x i)*f (x j)) := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [mul_comm (f (x i))]
    _ ≤ ∑ i : C, ∑ j : C, (1 + if i = j then b else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
    _ = _ := by simp [sum_add_distrib]; ring

def reading (a : F → ℝ) (h : ℝ) (x : C → F) := ∑ i, a (x i)/h

theorem read_moments (C : Type*) [Fintype C] [DecidableEq C] (d : Price p a h g) :
    (∑ x : C → F, mass p x * reading a h x = Fintype.card C) ∧
    ∑ x : C → F, mass p x * (reading a h x)^2 ≤
      (Fintype.card C:ℝ)^2+18*Fintype.card C*(g/h) := by
  have hh : 0 < h := by linarith only [d.h_high]
  have hf : ∑ z, p z * (a z / h) = 1 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, d.a_sum, mul_inv_cancel₀ hh.ne']
  constructor
  · simp only [reading, mul_sum]
    rw [sum_comm]
    simp only [one d.p_sum _ (fun z => a z / h), hf, sum_const, card_univ,
      nsmul_eq_mul,mul_one]
  · rw [show 18*Fintype.card C*(g/h) = 18*(g/h)*Fintype.card C by ring]
    apply estimate (f:=fun z => a z/h) d.p_sum hf
    rw [show (∑ z, p z * (a z / h) ^ 2) = (∑ z, p z * a z ^ 2) / h^2 by
      simp only [div_eq_mul_inv, mul_pow, inv_pow, ← mul_assoc, ← sum_mul]]
    refine le_trans (div_le_div_of_nonneg_right d.second (by positivity : 0 ≤ h^2)) ?_
    apply le_of_eq
    field_simp

theorem iid_interval (C : Type*) [Fintype C] [DecidableEq C] (d : Price p a h g)
    {K r : ℝ} (hk : 1 < K) (ha : 0 < r) (ha₁ : r*log K ≤ K) (ha₂ : r ≤ K)
    (hbudget : 1000000*K ≤ Fintype.card C*log K)
    (hl₀ : r ≤ (Fintype.card C:ℝ)/2) (hl₁ : (Fintype.card C:ℝ)/2 ≤ K)
    (hl₂ : log K/2 ≤ log ((Fintype.card C:ℝ)/2)) :
    ∃ t, r ≤ t ∧ t ≤ K ∧
      bill (fun x : C → F => mass p x) (reading a h) (g/h) t * log K ≤ log t := by
  have hh : 0 < h := by linarith only [d.h_high]
  have hg : 0 < g := hh.trans_le d.ge
  obtain ⟨h₁,h₂⟩ := read_moments C d
  apply logarithmic_cost (mass_nonneg d.p_nonneg) (mass_sum C d.p_sum)
    (fun _ => sum_nonneg (fun i _ => div_nonneg (d.a_nonneg _) hh.le))
    hk ha ha₁ ha₂ (by positivity) hbudget hl₀ hl₁ hl₂ h₁ h₂
  have he : (univ.filter (fun x : C → F => reading a h x < (Fintype.card C:ℝ)/2)) =
      lower C a h (1/2) := by
    ext x
    simp only [mem_filter, mem_univ, true_and,lower, reading, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv _ h, div_lt_iff₀ hh]
    ring_nf
  unfold reading at he
  rw [he]
  apply le_trans (low_probability C d (by norm_num : (0:ℝ) ≤ 1/2))
  unfold bound
  apply le_of_eq
  congr 2
  field_simp
  ring

end
end WeightBlocks.Deadline
