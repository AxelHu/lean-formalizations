import AnchorTest

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

/-! One uniform bound for every frame and every linear scale.
The matrix field can be given only on the proposed exceptional event.
A Taylor polynomial may be chosen separately at each anchor. -/

variable {A Ω ν ι κ : Type} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ν] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {s : Set A} {m : ℕ}

def Sample (P : Matrix κ ι (MvPolynomial ν ℝ)) (sval : ι → ℝ)
    (J : κ → ι) (y : ν ⊕ Lower ι → ℝ) (L ε : ℝ) : Prop :=
  (∀ i j, |eval (front y) (P i j)| ≤ L) ∧
    ∃ Q : Matrix κ ι ℝ, (∀ i j, |Q i j| ≤ L) ∧
     (∀ i j, |eval (front y) (P i j) - Q i j| ≤ ε) ∧
     ¬ LinearIndependent ℝ (cols (Q * chart sval (back y)) J).col

theorem rank_loss (hs : IsCompact s)
    (C : OpenChart μ s (Fintype.card κ * (m + 1)) (ν ⊕ Lower ι)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ s, ∀ sval : ι → ℝ, (∀ i, 0 < sval i) → Antitone sval →
      ∀ J : κ → ι, Function.Injective J → ∀ j i, J j < i →
      ∀ L b ε : ℝ, K ≤ L → 0 < b → 0 ≤ ε →
      sensitivity ι κ L * ε < δ * (sval i / sval (J j) * b / 2) →
      ∀ E : Set Ω,
      (∀ w ∈ E, (a,w) ∈ C.domain → ‖C.coords (a,w)‖ ≤ K →
        ∃ P : Matrix κ ι (MvPolynomial ν ℝ),
           (∀ t k, (P t k).totalDegree ≤ m) ∧
           b ≤ |(cols (P.map (eval (front (C.coords (a,w))))) (Function.update J j i)).det| ∧
           ∀ y ∈ E, (a,y) ∈ C.domain → ‖C.coords (a,y)‖ ≤ K →
             Sample P sval J (C.coords (a,y)) L ε) →
      δ ≤ μ.real Eᶜ := by
  obtain ⟨K,hK,δ,hd,hc⟩ := all_escape hs C
  refine ⟨K,hK,δ,hd,?_⟩
  intro a ha sval hp hm J hJ j i hij L b ε hl hb he hsmall E H
  by_cases h : ∃ w ∈ E, (a,w) ∈ C.domain ∧ ‖C.coords (a,w)‖ ≤ K
  · obtain ⟨w,hw,hwD,hK'⟩ := h
    obtain ⟨P,hdeg,hb',hE⟩ := H w hw hwD hK'
    have hz : ‖front (C.coords (a,w))‖ ≤ K := by
      apply (pi_norm_le_iff_of_nonneg (show 0 ≤ K by linarith)).2
      intro l
      exact (norm_le_pi_norm _ (Sum.inl l)).trans hK'
    obtain ⟨u,hu,hu'⟩ := two_anchors P J hJ j hij hp hK _ hz hb'
    have hn : zoom P sval J ≠ 0 := by
      intro eq
      rw [eq, map_zero, abs_zero] at hu'
      have hpos : 0 < sval i / sval (J j) * b / 2 := by
        exact div_pos (mul_pos (div_pos (hp _) (hp _)) hb) (by linarith)
      exact hu'.not_gt hpos
    refine (hc a ha _ (zoom_degree P sval J m hdeg) hn u hu).trans (measureReal_mono ?_)
    intro y hy hE'
    obtain ⟨hyD,hyK,hval⟩ := hy
    obtain ⟨hP,Q,hQ,hclose,hdep⟩ := hE y hE' hyD hyK
    have hv := small_value P hp hm J _ hK hl hyK he hP Q hQ hclose
      (Matrix.det_eq_zero_of_not_linearIndependent_cols hdep)
    exact hsmall.not_ge (((mul_le_mul_of_nonneg_left hu' hd.le).trans hval).trans hv)
  · have hz : ‖(0 : ν ⊕ Lower ι → ℝ)‖ ≤ K := by
      rw [norm_zero]
      linarith
    refine (hc a ha 1 (by simp) one_ne_zero 0 hz).trans (measureReal_mono ?_)
    intro y hy hyE
    exact h ⟨y,hyE,hy.1,hy.2.1⟩

end FlagRecovery.Smooth
