import MomentCorrections

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

theorem time_mono {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (s : S) :
    P.atTime f n s ≤ P.atTime g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact P.step_mono fun _ => ih _

theorem time_le_self (f : S → ℝ) (sup : ∀ s, P.step f s ≤ f s) (n : ℕ) (s : S) :
    P.atTime f n s ≤ f s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih => exact (P.step_mono fun _ => ih _).trans (sup s)

def rawSecond (g : S → I → ℝ) (s : S) (n : ℕ) :=
  (P.lift g).atTime (fun t => t.2^2) n (s,0)

variable {P} {g : S → I → ℝ}

theorem super_variance {D J : ℝ} {ψ : S → ℝ} (w : Walk (P.lift g) Prod.snd (raised ψ) D J)
    (h : S → ℝ) (hh : ∀ s, (∑ i, P.p s i * (P.increment g ψ s i)^2) + P.step h s ≤ h s)
    (s : S × ℝ) :
    (P.lift g).step (fun t => (raised ψ t)^2 + h t.1) s ≤ (raised ψ s)^2 + h s.1 := by
  have hv := w.variance_origin 0 s
  simp only [sub_zero] at hv
  rw [step_add, hv]
  have hsq : (P.lift g).step (fun t => (raised ψ t - raised ψ s)^2) s =
      ∑ i, P.p s.1 i * (P.increment g ψ s.1 i)^2 := by
    rw [step]
    simp only [P.jump_eq]
    rfl
  rw [hsq, add_comm _ ((raised ψ s)^2), add_assoc]
  exact add_le_add (le_refl _) (hh _)

theorem positive_spread {a G : ℝ}
    (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (h₁ : P.Decays (P.drift g))
    (h₂ : P.Decays (fun s => P.second g s - a))
    {s : S} (unbd : ∀ C : ℝ, ∃ n, C < P.rawSecond g s n) :
    0 < a := by
  by_contra! ha
  let ψ := P.poisson (P.drift g)
  let h := P.poisson (fun s => P.second g s - a)
  let F := fun t : S × ℝ => (raised ψ t)^2 + h t.1
  obtain ⟨D,hD,bψ⟩ := h₁.bound
  obtain ⟨L,_,bh⟩ := h₂.bound
  have w : Walk (P.lift g) Prod.snd (raised ψ) D (G+D+D) :=
    P.lift_walk g ψ hD (by positivity) bψ (P.mean_zero g h₁) (P.corrected_bound g bg bψ)
  have hs (t : S × ℝ) : (P.lift g).step F t ≤ F t := by
    refine super_variance w h (fun r => ?_) t
    change P.second g r + P.step h r ≤ h r
    have eq : h r = P.second g r - a + P.step h r := h₂.equation r
    linarith
  have dom (t : S × ℝ) : t.2^2 ≤ 2*F t + (2*D^2+2*L) := by
    have h1 : -L ≤ h t.1 := (abs_le.mp (bh t.1)).1
    have h2 : (ψ t.1)^2 ≤ D^2 := sq_le_sq' (abs_le.mp (bψ t.1)).1 (abs_le.mp (bψ t.1)).2
    unfold F raised
    linarith [sq_nonneg (t.2+2*ψ t.1)]
  obtain ⟨n,hn⟩ := unbd (2*F (s,0) + (2*D^2+2*L))
  have bound := (P.lift g).time_mono dom n (s,0)
  simp only [time_add, time_const, time_smul] at bound
  unfold rawSecond at hn
  linarith [(P.lift g).time_le_self F hs n (s,0)]

end Chain
end FlagRecovery.Barrier
