module
public import CommutingLifts.LieVerticesCountingIntervals

/-!
# One-step inversion on a principal ideal and affine restriction multiplicities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V E : Subgroup G} {p : ℕ} [hp : Fact p.Prime]

def interval (p : ℕ) (X : Type) [MulAction G X] (V E : Subgroup G) :=
  (family p G X).filter (fun Q => V ≤ Q ∧ Q ≤ E)

def IntervalMarks (p : ℕ) (X : Type) [MulAction G X] (E : Subgroup G)
    (w : Subgroup G → ℕ) (y : ℕ → ℕ) :=
  ∀ V ≤ E, y (height p V) =
    ∑ Q ∈ interval p X V E, w Q * size p (height p Q - height p V)

theorem interval_step {w : Subgroup G → ℕ} {y : ℕ → ℕ}
    (hE : Supported E X p) (h : IntervalMarks p X E w y) (hv : V ≤ E) :
    y (height p V) = w V + (p ^ (height p E - height p V) - 1) * y (height p V + 1) := by
  let f (Q : Subgroup G) := if Q ≤ E then w Q else 0
  have hm (U : Subgroup G) :
      Marks.weighted p X f U = if U ≤ E then y (height p U) else 0 := by
    rw [weighted_eq]
    split
    next hu =>
      conv_rhs => rw [h U hu, interval, ← filter_filter, sum_filter]
      apply sum_congr rfl
      intro R _
      simp only [f, ite_mul, zero_mul]
    next hu =>
      apply sum_eq_zero
      intro R hR
      have hr : ¬ R ≤ E := fun he => hu ((mem_filter.mp hR).2.trans he)
      simp [f,hr]
  have ht := Marks.step_inverse (supported_iff.mp (supported_down hE hv)) f
  have hn (Q : Subgroup G) (hq : Q ∈ nextLevel p X V) :
      Marks.weighted p X f Q = if Q ≤ E then y (height p V + 1) else 0 := by
    rw [hm,height_next hq]
  change Marks.weighted p X f V = f V + (p-1) *
    ∑ U ∈ nextLevel p X V, Marks.weighted p X f U at ht
  have hc := below_card hE hv
  unfold below at hc
  rw [hm, ite_eq_left hv, sum_congr rfl hn, ← sum_filter, sum_const, smul_eq_mul,
    ← mul_assoc, mul_comm (p-1), hc] at ht
  simpa only [f,ite_eq_left hv] using ht

theorem relative_card (hE : Supported E X p) (hv : V ≤ E) :
    V.relIndex E = p ^ (height p E - height p V) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := V))
  have h := V.relIndex_mul_card E
  rw [inf_eq_left.mpr hv] at h
  rw [h, card_height hE, card_height (supported_down hE hv),
    ← pow_add, Nat.sub_add_cancel (height_le hE hv)]

theorem affine_arithmetic {a u b m : ℕ} (hu : u < a) (hb : b ≤ u)
    (h : size p (a-b) = p^(u-b) * m + (p^(u-b)-1) * size p (a-(b+1))) :
    m = (p^(a-u)-1) * size p (a-b-1) := by
  have h₁ : a-(b+1) = a-b-1 := by omega
  have h₂ : size p (a-b) = (p^(a-b)-1) * size p (a-b-1) := by
    have ht := size_succ p (a-b-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ a-b by omega)] at ht
  have h₃ : p^(a-b)-1 = p^(u-b) * (p^(a-u)-1) + (p^(u-b)-1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one, show u-b+(a-u) = a-b by omega]
    have hle := Nat.pow_le_pow_right hp.out.pos (show u-b ≤ a-b by omega)
    have hpos := pow_pos hp.out.pos (u-b)
    omega
  rw [h₁,h₂,h₃,add_mul,mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) (Nat.add_right_cancel h.symm)

/-- In this interval the ambient rank is a, the restricting subgroup is E. -/
theorem affine_rule {m : Subgroup G → ℕ} {a : ℕ} (hE : Supported E X p)
    (ha : height p E < a) (hv : V ≤ E)
    (h : IntervalMarks p X E (fun Q => Q.relIndex E * m Q) (fun b => size p (a-b))) :
    m V = (p ^ (a - height p E) - 1) * size p (a - height p V - 1) := by
  have ht := interval_step hE h hv
  rw [relative_card hE hv] at ht
  exact affine_arithmetic ha (height_le hE hv) ht

end
end CommutingLifts.LieVertices.Counting
