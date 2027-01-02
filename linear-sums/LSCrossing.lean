import LSProgression

/-! First crossing: every intermediate scale is retained even in the presence of
exceptionally good approximations among the coefficients. All logs here are natural. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

theorem initial_bound (p N : ℕ) :
    ∀ x ∈ initial p N, |x| ≤ ((2:ℝ)^p)⁻¹ := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,hi',rfl⟩ := mem_progression hu
  have h : |(i:ℝ)| ≤ (2:ℝ)^N := by
    have h' := abs_le.mpr (And.intro hi hi')
    exact_mod_cast h'
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((2:ℝ)^(p+N))⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^(p+N))⁻¹)).trans ?_
  rw [pow_add]
  apply le_of_eq
  field_simp

theorem box_early {L : ℕ} (hL : 0 < L) (as : List ℝ)
    (p N t : ℕ) (ht : t ≤ p+N) :
    ((t:ℝ)-p) * Real.log 2 ≤ logCount (2^t) (box L (initial p N) as) := by
  have h := (initial_count p N t ht).trans (count_mono _
    (box_contains (initial_small p N) as hL))
  have hh : (2:ℝ)^(t-p) ≤ (count (2^t) (box L (initial p N) as) : ℝ) := by
    exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hlog
  have hsub : (t:ℝ)-p ≤ ((t-p:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : t ≤ t-p+p)
  exact (mul_le_mul_of_nonneg_right hsub (Real.log_nonneg (by norm_num))).trans hlog

theorem dyadic_step (X : Finset ℝ) (t : ℕ) :
    count (2^t) X ≤ count (2^(t+1)) X := by
  have inc : grid (2^t) X ⊆ (grid (2^(t+1)) X).image (fun i => i / 2) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    refine mem_image.mpr ⟨_,mem_image_of_mem _ hx,?_⟩
    have h := carry ((2:ℝ)^t*x) ((2:ℝ)^t*x)
    simp only [mem_insert,mem_singleton] at h
    rw [show (2:ℝ)^(t+1)*x = 2^t*x+2^t*x by ring]
    omega
  exact (card_le_card inc).trans card_image_le

theorem first_crossing (X : Finset ℝ) (hx : X.Nonempty) (B : ℕ)
    (s C : ℝ) (hs : 0 < s) (hc : 0 ≤ C)
    (early : ∀ t ≤ B, s*t - C ≤ logCount (2^t) X) :
    ∃ b ≥ B, logCount (2^b) X ≤ s*b ∧
      ∀ t ≤ b, s*t - (C+s) ≤ logCount (2^t) X := by
  have cut : ∃ b : ℕ, B ≤ b ∧ logCount (2^b) X ≤ s*b := by
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.log (X.card:ℝ) / s)
    rw [div_lt_iff₀ hs, mul_comm] at hm
    refine ⟨m+B,by omega,?_⟩
    have h : count (2^(m+B)) X ≤ X.card := card_image_le
    have h' : (0:ℝ) < count (2^(m+B)) X := Nat.cast_pos.mpr (count_pos _ hx)
    refine (Real.log_le_log h' (Nat.cast_le.mpr h)).trans ?_
    rw [Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  classical
  let b := Nat.find cut
  have hb : B ≤ b ∧ logCount (2^b) X ≤ s*b := Nat.find_spec cut
  refine ⟨b,hb.1,hb.2,?_⟩
  intro t ht
  by_cases h : t ≤ B
  · linarith [early t h]
  · obtain _ | t := t
    · omega
    have hn := Nat.find_min cut (m:=t) (show t < b by omega)
    have hprev : s*t < logCount (2^t) X :=
      lt_of_not_ge (fun he => hn ⟨by omega,he⟩)
    have h₁ : 0 < (count (2^t) X : ℝ) := Nat.cast_pos.mpr (count_pos _ hx)
    have mono : logCount (2^t) X ≤ logCount (2^(t+1)) X :=
      Real.log_le_log h₁ (Nat.cast_le.mpr (dyadic_step X t))
    rw [Nat.cast_succ]
    linarith

theorem select_depth {s : ℝ} (hs : 0 < s) (hs' : s ≤ Real.log 2)
    {L : ℕ} (hL : 0 < L) (as : List ℝ) (p N : ℕ) :
    ∃ b ≥ p+N, logCount (2^b) (box L (initial p N) as) ≤ s*b ∧
      ∀ t ≤ b, s*t - (p*Real.log 2+s) ≤ logCount (2^t) (box L (initial p N) as) := by
  have hx := ((initial_small p N).box_bound L as).zero
  refine first_crossing _ ⟨_,hx⟩ (p+N) s _ hs
    (mul_nonneg (Nat.cast_nonneg _) (hs.le.trans hs')) ?_
  intro t ht
  have h := box_early hL as p N t ht
  linarith [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) t)]

end LinearSums
