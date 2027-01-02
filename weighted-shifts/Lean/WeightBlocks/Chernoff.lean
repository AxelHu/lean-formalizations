module
public import WeightBlocks.Tail

/-!
# A uniform lower deviation bound for the original sampling law
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real

variable {C F : Type*} [Fintype C] [Fintype F] [DecidableEq C]
variable {p a : F → ℝ} {h g ε : ℝ}

omit [Fintype F] [DecidableEq C] in
theorem mass_nonneg (hp : ∀ x, 0 ≤ p x) (x : C → F) :
    0 ≤ mass p x := prod_nonneg fun i _ => hp (x i)

theorem mass_sum (C : Type*) [Fintype C] [DecidableEq C] (hp : ∑ x, p x = 1) :
    ∑ x : C → F, mass p x = 1 := by
  have h := Fintype.prod_sum (fun _ : C => p)
  simpa only [hp,prod_const_one,mass] using h.symm

theorem total_transform (d : Price p a h g) (v : ℝ) (hv : 0 ≤ v) :
    ∑ x : C → F, mass p x * exp (-(v * ∑ i, a (x i))) ≤
      exp (Fintype.card C * (-v*h + v^2*(18*g*h))) := by
  let z (u : F) := p u * exp (-(v * a u))
  have hj : 0 ≤ ∑ u, z u := sum_nonneg fun u _ =>
    mul_nonneg (d.p_nonneg u) (exp_pos _).le
  rw [exp_natCast_mul]
  apply le_trans _ (pow_le_pow_left₀ hj (d.transform v hv) (Fintype.card C))
  rw [← card_univ, ← prod_const, Fintype.prod_sum]
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  simp only [mass,mul_sum,← sum_neg_distrib,exp_sum,z,prod_mul_distrib]

def lower (C : Type*) [Fintype C] [DecidableEq C] (a : F → ℝ) (h ε : ℝ) :
    Finset (C → F) :=
  {x | (∑ i, a (x i)) < (1-ε) * Fintype.card C * h}

def bound (L : ℕ) (h g ε : ℝ) : ℝ := exp (-(ε^2 * L * h / (72 * g)))

theorem low_probability (C : Type*) [Fintype C] [DecidableEq C]
    (d : Price p a h g) (he : 0 ≤ ε) :
    ∑ x ∈ lower C a h ε, mass p x ≤ bound (Fintype.card C) h g ε := by
  have hg : 0 < g := by linarith only [d.h_high,d.ge]
  let v := ε/(36*g)
  have hv : 0 ≤ v := by unfold v; positivity
  let t := (1-ε) * Fintype.card C * h
  have hb := total_transform (C:=C) d v hv
  have hp : (∑ x ∈ lower C a h ε, mass p x) * exp (-(v*t)) ≤
      exp (Fintype.card C * (-v*h + v^2*(18*g*h))) := by
    rw [sum_mul]
    apply le_trans _ hb
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (lower C a h ε))
      (fun x _ _ => mul_nonneg (mass_nonneg d.p_nonneg x) (exp_pos _).le))
    refine sum_le_sum fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (le_of_lt (mem_filter.mp hx).2) hv)))
        (mass_nonneg d.p_nonneg x)
  apply le_of_mul_le_mul_right _ (exp_pos (-(v*t)))
  unfold bound
  rw [← exp_add]
  apply le_trans hp
  apply le_of_eq
  congr 1
  unfold v t
  field_simp
  ring

end
end WeightBlocks.Pool
