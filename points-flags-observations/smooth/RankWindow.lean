import RankLoss
import Posterior

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

/-! The score measures the ratio of an exchanged singular scale to
the Taylor error. Only a one-sided bound is used, so the score may
be negative away from the selected times. -/

variable {A Ω ν ι κ : Type} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    [Fintype ν] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {s : Set A} {m : ℕ}

def RankWindow (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ)
    (C : OpenChart ρ s (Fintype.card κ * (m + 1)) (ν ⊕ Lower ι))
    (K L b score loss : ℝ) : Prop :=
  ∃ a ∈ s, ∃ sval : ι → ℝ, (∀ i, 0 < sval i) ∧ Antitone sval ∧
    ∃ J : κ → ι, Function.Injective J ∧ ∃ j i, J j < i ∧
    ∃ ε : ℝ, 0 ≤ ε ∧ score * ε ≤ sval i / sval (J j) ∧
    ∃ E : Set Ω, ρ.real Eᶜ ≤ loss ∧
      ∀ w ∈ E, (a,w) ∈ C.domain → ‖C.coords (a,w)‖ ≤ K →
        ∃ P : Matrix κ ι (MvPolynomial ν ℝ),
          (∀ t k, (P t k).totalDegree ≤ m) ∧
          b ≤ |(cols (P.map (eval (front (C.coords (a,w))))) (Function.update J j i)).det| ∧
          ∀ y ∈ E, (a,y) ∈ C.domain → ‖C.coords (a,y)‖ ≤ K →
            Sample P sval J (C.coords (a,y)) L ε

theorem force_loss {δ b G c R ε : ℝ} (hd : 0 < δ) (hb : 0 < b) (hR : 0 < R)
    (he : 0 ≤ ε) (hg : G * ε ≤ R) (hc : c * 2 / (δ * b) < G) :
    c * ε < δ * (R * b / 2) := by
  rcases he.eq_or_lt with h | h
  · rw [← h,mul_zero]
    positivity
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hd hb)).1 hc) h
  have h₂ := mul_le_mul_of_nonneg_right hg (mul_pos hd hb).le
  linarith

theorem rank_window_loss (hs : IsCompact s)
    (C : OpenChart ρ s (Fintype.card κ * (m + 1)) (ν ⊕ Lower ι)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ L b : ℝ, K ≤ L → 0 < b → ∃ k : ℕ, ∀ G u : ℝ, (k : ℝ) < G →
        RankWindow κ m C K L b G u → δ ≤ u := by
  obtain ⟨K,hK,δ,hd,hl⟩ := rank_loss hs C
  refine ⟨K,hK,δ,hd,?_⟩
  intro L b hL hb
  obtain ⟨k,hk⟩ := exists_nat_ge (sensitivity ι κ L * 2 / (δ * b))
  refine ⟨k,?_⟩
  intro G u hG h
  obtain ⟨a,ha,sval,hp,hm,J,hJ,j,i,hij,ε,he,hg,E,hu,hE⟩ := h
  have hsmall := force_loss hd hb (div_pos (hp i) (hp (J j))) he hg (hk.trans_lt hG)
  exact (hl a ha sval hp hm J hJ j i hij L b ε hL hb he hsmall E hE).trans hu

end FlagRecovery.Smooth
