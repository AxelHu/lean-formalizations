module
public import WeightBlocks.Law

/-!
# Finite product laws from scalar prices
The tests include indicators of arbitrary members of each family.
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Real Finset
open scoped Classical

variable {I F : Type*} [Fintype I] [Fintype F]
variable {p : F → ℝ} {a : I → F → ℝ} {g h : I → ℝ}
variable {N L : ℕ} {ε D α : ℝ}

def Frostman (N : ℕ) (p : F → ℝ) (a : I → F → ℝ) (cost : I → ℝ) : Prop :=
  ∃ μ : (Fin N → F) → ℝ, Law μ ∧
    ∀ j, ∀ v : Fin N → F → ℝ, (∀ i, Test p (a j) (v i)) →
      ∑ z, μ z * ∏ i, v i (z i) ≤ cost j

variable [Nonempty I]

theorem direct_frostman
    (P : ∀ i, Price p (a i) (h i) (g i))
    (he : 0 ≤ ε) (hd : 0 < D)
    (hres : (∑ i, (1+L*h i/g i) * bound L (h i) (g i) ε) ≤ D/2)
    (hcost : (L:ℝ) + D ≤ N) :
    Frostman N p a (fun i => 2*exp (-demand L 1 ε (h i))) := by
  let r (i : I) := ⌈L*h i/g i⌉₊
  have hh (i : I) : 0 ≤ h i := le_trans zero_le_one (P i).h_high
  have hg (i : I) : 0 < g i := by linarith only [(P i).ge,(P i).h_high]
  have ht (i : I) : demand L 1 ε (h i) ≤ r i * g i := by
    have hl := (div_le_iff₀ (hg i)).mp (Nat.le_ceil (L*h i/g i))
    unfold demand r
    linarith only [hl,mul_nonneg he (mul_nonneg (Nat.cast_nonneg L) (hh i))]
  have hb : (∑ i, r i * bound L (h i) (g i) ε) ≤ D/2 := by
    apply le_trans _ hres
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [add_comm]
    exact (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg L) (hh i)) (hg i).le)).le
  obtain ⟨S,hs⟩ := direct_schedule (Fin L) P he hd r (N:=N)
    (by rw [Fintype.card_fin]; exact ht) (by rw [Fintype.card_fin]; exact hb)
    (by rw [Fintype.card_fin]; exact hcost)
  refine ⟨S.output,S.output_law P,fun j v hv => ?_⟩
  simpa only [card_singleton, Nat.cast_one, mul_one, Fintype.card_fin] using
    S.test P j v hv {univ} (fun x _ => mem_singleton.mpr (hs x))

theorem reserve_unit {u v : ℝ} (hv : 0 < v) (he : 0 < ε) (ha : 0 ≤ α) (L : ℕ) :
    α*(L*u/v) * bound L u v ε ≤ 72*α/(ε^2) := by
  let z := ε^2 * L * u/(72*v)
  have hu : z * exp (-z) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),one_mul]
    linarith only [add_one_le_exp z]
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 72*α/(ε^2) by positivity)
  rw [mul_one] at h₁
  apply le_trans _ h₁
  apply le_of_eq
  change α*(L*u/v) * exp (-z) = _
  rw [← mul_assoc (72*α/(ε^2))]
  congr 1
  unfold z
  field_simp

def subsets (L N : ℕ) : Finset (Finset (Fin L)) := {s | s.card ≤ N}

theorem compressed_frostman
    (P : ∀ i, Price p (a i) (h i) (g i))
    (he : 0 < ε) (hd : 0 < D) (ha : 0 ≤ α) (hb : α ≤ 1)
    (hres : (Fintype.card I:ℝ) * (72*α/(ε^2)) ≤ D/2)
    (hcost : L*α + D + (Fintype.card I:ℝ) ≤ N+1) :
    Frostman N p a (fun i => 2*(subsets L N).card * exp (-demand L α ε (h i))) := by
  let y (i : I) := α*(L*h i/g i)
  have hh (i : I) : 0 ≤ h i := le_trans zero_le_one (P i).h_high
  have hg (i : I) : 0 < g i := by linarith only [(P i).ge,(P i).h_high]
  have hy (i : I) : 0 ≤ y i :=
    mul_nonneg ha (div_nonneg (mul_nonneg (Nat.cast_nonneg L) (hh i)) (hg i).le)
  have ht (i : I) : demand L α ε (h i) ≤ y i * g i := by
    unfold y
    rw [demand,mul_assoc α,div_mul_cancel₀ _ (hg i).ne']
    apply mul_le_mul_of_nonneg_left _ ha
    linarith only [mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg L) (hh i))]
  have hc : (∑ i, y i * bound L (h i) (g i) ε) ≤ D/2 := by
    apply le_trans _ hres
    simpa only [sum_const,card_univ,nsmul_eq_mul,y] using
      sum_le_sum (s:=univ) (fun i _ => reserve_unit (u:=h i) (hg i) he ha L)
  obtain ⟨S⟩ := joint_schedule (Fin L) P ha hb he.le hd hy (N:=N)
    (by rw [Fintype.card_fin]; exact ht) (by rw [Fintype.card_fin]; exact hc)
    (by rw [Fintype.card_fin]; exact hcost)
  refine ⟨S.output,S.output_law P,fun j v hv => ?_⟩
  have hsub (x) (hx : x ∈ S.accepted) : S.kept x ∈ subsets L N :=
    mem_filter.mpr ⟨mem_univ _,(Nat.le_add_right _ _).trans (S.fit x hx)⟩
  simpa only [Fintype.card_fin] using S.test P j v hv (subsets L N) hsub

end
end WeightBlocks.Pool
