module
public import TriplePrice.InitialWindow

/-!
# Exact initial motion of an anchored spectrum

Test the list of increments against *any* real function. In a sufficiently
short initial segment the result is exactly the corresponding test against
the displaced column weights. This includes ties in the initial spectrum.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Function
variable {K ι C : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype C]

def inc (p : ℕ → ℝ) (k : ℕ) := p (k+1) - p k

omit [DecidableEq ι] [Fintype C] in
theorem all_marked {Z : C → ℕ} (hz : ∀ x, Z x ≤ 1) {f : ι → C}
    (h : level Z f = Fintype.card ι) : ∀ i, Z (f i) = 1 := by
  have he : (∑ i, Z (f i)) = ∑ _ : ι, (1 : ℕ) := by simpa [level] using h
  exact fun i => (sum_eq_sum_iff_of_le fun i _ => hz (f i)).mp he i (mem_univ i)

variable {w : Value K} {A : Matrix ι C K} {Z : C → ℕ} {b d : C → ℝ}
variable {t : ℝ} {p q : ℕ → ℝ}

/-- Each step exchanges a moving column for a stationary one. The potential
of the current frame keeps track of all unspent column velocities. -/
theorem spectral_motion (hz : ∀ x, Z x ≤ 1) (hd : ∀ x, Z x = 1 → d x = 0)
    (ht : Persists w A b d Z t)
    (hp : ∀ k ≤ Fintype.card ι, Minimum w A b Z k (p k))
    (hq : ∀ k ≤ Fintype.card ι, Minimum w A (line b d t) Z k (q k))
    {f₀ : ι → C} (h₀ : Attains w A (line b d t) Z 0 (q 0) f₀)
    (φ : ℝ → ℝ) :
    ∑ k ∈ range (Fintype.card ι), φ (inc q k - inc p k) =
      ∑ i, φ (-t * d (f₀ i)) := by
  let a := fun x => φ (-t * d x)
  let L := fun f : ι → C => ∑ i, a (f i)
  have walk (k : ℕ) (hk : k ≤ Fintype.card ι) :
      ∃ f, Attains w A (line b d t) Z k (q k) f ∧
        (∑ j ∈ range k, φ (inc q j - inc p j)) + L f = L f₀ + k * φ 0 := by
    induction k with
    | zero => exact ⟨f₀, h₀, by simp⟩
    | succ k ih =>
      have he := (Nat.le_succ k).trans hk
      obtain ⟨f, hf, hL⟩ := ih he
      obtain ⟨j, x, _, hx, hg⟩ := next_exchange hz (hq k he) (hq _ hk) hf
      have hf' := (ht (hp _ he) (hq _ he) hf).2.2
      have hg' := (ht (hp _ hk) (hq _ hk) hg).2.2
      have h₁ := hf.2.2
      have h₂ := hg.2.2
      rw [score_line, hf'] at h₁
      rw [score_line, hg'] at h₂
      have hstep : inc q k - inc p k = -t * d (f j) := by
        have hsum := update_total f j x d
        rw [hd x hx, add_zero] at hsum
        unfold inc
        linarith only [h₁, h₂, congrArg (fun z => t * z) hsum]
      refine ⟨_, hg, ?_⟩
      rw [sum_range_succ, hstep, Nat.cast_succ]
      have hl : L (update f j x) + a (f j) = L f + a x := update_total f j x a
      have hzero : a x = φ 0 := by simp [a, hd x hx]
      rw [hzero] at hl
      change (∑ j ∈ range k, φ (inc q j - inc p j)) + a (f j) + _ = _
      linarith only [hL, hl]
  obtain ⟨f, hf, hL⟩ := walk _ le_rfl
  have he : L f = Fintype.card ι * φ 0 := by
    have hst (i : ι) : d (f i) = 0 := hd _ (all_marked hz hf.2.1 i)
    simp [L, a, hst]
  rw [he] at hL
  exact add_right_cancel hL

end TriplePrice.Profile
