import LSRound

/-! From the first crossing to a uniform power bound for the rounded digit. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def Short (T : ℝ) (P : Finset ℝ) : Prop := ∀ x ∈ P, ∀ y ∈ P, |T*x-T*y| ≤ 1

theorem before_round {R T : ℝ} (hR : 0 < R) (hT : 4*R ≤ T)
    {x y : ℝ} (h : |4*R*rnd T x - 4*R*rnd T y| ≤ 1) : |R*x-R*y| ≤ 1 := by
  have ht : 0 < T := by linarith
  have aux (z : ℝ) : |4*R*rnd T z - 4*R*(z+1/2)| ≤ 1 := by
    have hh := rnd_error ht z
    rw [← mul_sub,abs_mul,abs_of_pos ht] at hh
    rw [← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < 4*R)]
    exact (mul_le_mul_of_nonneg_right hT (abs_nonneg _)).trans hh
  obtain ⟨x₁,x₂⟩ := abs_sub_le_iff.mp (aux x)
  obtain ⟨y₁,y₂⟩ := abs_sub_le_iff.mp (aux y)
  obtain ⟨r₁,r₂⟩ := abs_sub_le_iff.mp h
  apply abs_sub_le_iff.mpr
  constructor <;> linarith

theorem local_after_round {X : Finset ℝ} {n : ℕ} (hx : Small X n)
    {R T : ℝ} (hR : 0 < R) (hT : 4*R ≤ T)
    {P : Finset ℝ} (hp : P ⊆ digits T X) (hs : Short (4*R) P) :
    P.card * count R X ≤ 12 * 2^n * (digits T X).card := by
  have ht : 0 < T := by linarith
  let A := X.filter (fun x => rnd T x ∈ P)
  have eq : digits T A = P := by
    ext z
    simp only [digits, A, mem_image, mem_filter]
    constructor
    · rintro ⟨x,⟨_,h⟩,rfl⟩
      exact h
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hp hz)
      exact ⟨x,⟨hx,hz⟩,rfl⟩
  have hA : Short R A := by
    intro x hx y hy
    exact before_round hR hT (hs _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  have h := uniform_local hx (filter_subset (fun x => rnd T x ∈ P) X) hR
    (by linarith : R ≤ T) hA
  rw [← digits_card ht A,eq,← digits_card ht X] at h
  exact h

def massCost (n : ℕ) (C s : ℝ) : ℝ := (12*2^n:ℝ) * Real.exp (C+2*s)

theorem local_power {X : Finset ℝ} {n b : ℕ} (hx : Small X n)
    {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    (he : ∀ t ≤ b, s*t-C ≤ logCount (2^t) X)
    (P : Finset ℝ) (hp : P ⊆ digits (2^b) X)
    (t : ℕ) (ht : t ≤ b) (hl : Short (2^t) P) :
    (P.card : ℝ) * Real.exp (s*t) ≤
    massCost n C s * (digits (2^b) X).card := by
  by_cases h : t < 2
  · have hh : s*t ≤ C + 2*s := by
      have hu : (t:ℝ) ≤ 2 := by exact_mod_cast h.le
      nlinarith
    have hn : (1:ℝ) ≤ 12*2^n := by
      have h₂ := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)
      linarith
    have hv : Real.exp (s*t) ≤ massCost n C s :=
      (Real.exp_le_exp.mpr hh).trans (le_mul_of_one_le_left (Real.exp_pos _).le hn)
    rw [mul_comm (massCost _ _ _)]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card hp)) hv
      (Real.exp_pos _).le (Nat.cast_nonneg _)
  · let r := t-2
    have hr : t = r + 2 := by dsimp [r]; omega
    have hr' : (2:ℝ)^t = 4*2^r := by rw [hr,pow_add]; ring
    rw [hr'] at hl
    have hR : (0:ℝ) < 2^r := by positivity
    have hT : 4*(2:ℝ)^r ≤ 2^b := by
      rw [← hr']
      exact pow_le_pow_right₀ (by norm_num) ht
    have hcount : (P.card:ℝ) * count (2^r) X ≤
        (12:ℝ)*2^n*(digits (2^b) X).card := by
      exact_mod_cast local_after_round hx hR hT hp hl
    have h1 : Real.exp (s*r-C) ≤ (count (2^r) X:ℝ) :=
      (Real.exp_le_exp.mpr (he r (by omega))).trans_eq (Real.exp_log (Nat.cast_pos.mpr
        (count_pos _ ⟨_,hx.zero⟩)))
    have h2 : s*t = (s*r-C) + (C+2*s) := by
      rw [hr,Nat.cast_add]
      push_cast
      ring
    rw [h2,Real.exp_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans hcount)
      (Real.exp_pos _).le).trans_eq (by unfold massCost; ring)

end LinearSums
