import FWCluster

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X] {A : Set X} {p B t₀ : ℝ}

/-- The node count need not be uniform, and no localization is used
for the global bound. -/
def CanStep (A : Set X) (t₀ p B : ℝ) : Prop :=
  ∀ t ≥ t₀, ∀ a ∈ A, ∃ S : Finset X, Cluster A a t (t*p) B S

variable {ι : Type*} [Fintype ι] (z : ι → X) (hz : ∀ i, z i ∈ A)
include hz

theorem potential_iteration (hp : 1 < p) (ht : 1 ≤ t₀) (hB : 0 ≤ B)
    (h : CanStep A t₀ p B) (hne : A.Nonempty) (j : ℕ) :
    ∃ a ∈ A, ∑ i, depth (t₀*p^j) a (z i) ≤
      (2*(B+2))^j * (Fintype.card ι * t₀) := by
  induction j with
  | zero =>
    obtain ⟨a, ha⟩ := hne
    refine ⟨a,ha,?_⟩
    simpa using sum_le_sum (s := univ) (fun i _ => depth_le t₀ a (z i))
  | succ j ih =>
    obtain ⟨a,ha,hv⟩ := ih
    have hdeep : t₀ ≤ t₀ * p^j :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hp.le)
    obtain ⟨S,hs⟩ := h _ hdeep a ha
    obtain ⟨b,hb,hv'⟩ := hs.step z hz
    refine ⟨b,hs.nodes b hb,?_⟩
    rw [pow_succ p, ← mul_assoc, pow_succ' (2*(B+2)), mul_assoc (2*(B+2))]
    exact hv'.trans (mul_le_mul_of_nonneg_left hv (by linarith))

theorem potential_subpower {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T)
    (hp : 1 < p) (ht : 1 ≤ t₀) (hB : 0 ≤ B) (hpow : 2*(B+2) ≤ p^δ)
    (h : CanStep A t₀ p B) (hne : A.Nonempty) :
    ∃ a ∈ A, ∑ i, depth T a (z i) ≤
       2*(B+2)*T^δ * (Fintype.card ι * t₀) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hT hp
  obtain ⟨a,ha,hs⟩ := potential_iteration z hz hp ht hB h hne (j+1)
  have hp₀ := zero_le_one.trans hp.le
  have ht₀ := zero_le_one.trans ht
  have h₀ : 0 ≤ 2*(B+2) := by linarith
  have htime := hj'.le.trans (le_mul_of_one_le_left (pow_nonneg hp₀ _) ht)
  have hsmall : (2*(B+2))^j ≤ T^δ := by
    apply (pow_le_pow_left₀ h₀ hpow j).trans
    rw [← Real.rpow_mul_natCast hp₀, mul_comm δ, Real.rpow_natCast_mul hp₀]
    exact Real.rpow_le_rpow (pow_nonneg hp₀ _) hj hδ
  refine ⟨a,ha,?_⟩
  apply (sum_le_sum (fun i _ => depth_mono htime a (z i))).trans
  rw [pow_succ' (2*(B+2))] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmall h₀) (by positivity))

theorem witness_product [Nonempty ι] {g : ℝ} (hg : 1 < g) (hp : 1 < p)
    (ht : 1 ≤ t₀) (hB : 0 ≤ B) (hpow : 2*(B+2) ≤ p^((g-1)/g))
    (h : CanStep A t₀ p B) :
    ∃ a ∈ A, exp (-(((2*(B+2)*t₀+1) * Fintype.card ι)^g)) < ∏ i, dist a (z i) := by
  have hg₀ : 0 < g := by linarith
  have hδ : 0 ≤ (g-1)/g := div_nonneg (by linarith) hg₀.le
  let v : ℝ := (2*(B+2)*t₀+1) * Fintype.card ι
  have hc : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by nlinarith) hc
  have hT : 1 ≤ v^g := Real.one_le_rpow hv hg₀.le
  let i := Classical.arbitrary ι
  obtain ⟨a,ha,hs⟩ := potential_subpower z hz hδ hT hp ht hB hpow h ⟨z i,hz i⟩
  obtain ⟨S,hS⟩ := h t₀ le_rfl a ha
  apply Exists.intro a
  refine ⟨ha,remove_clipping hT (fun j => hS.diam _ ha _ (hz j)) (hs.trans_lt ?_)⟩
  have hv₀ := zero_lt_one.trans_le hv
  have hv' : 2*(B+2) * (Fintype.card ι * t₀) < v := by unfold v; linarith
  have he : (v^g)^((g-1)/g) * v = v^g := by
    rw [← Real.rpow_mul hv₀.le, mul_div_cancel₀ _ hg₀.ne',
        ← Real.rpow_add_one hv₀.ne', sub_add_cancel]
  convert mul_lt_mul_of_pos_left hv' (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le hT) ((g-1)/g)) using 1
  · ring
  · exact he.symm

end FiniteWhitney
