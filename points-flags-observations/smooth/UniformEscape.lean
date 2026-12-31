import PolynomialCoordinates

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

variable {A Ω ν : Type} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ν]

structure OpenChart (μ : Measure Ω) (s : Set A) (m : ℕ) (ν : Type) where
  domain : Set (A × Ω)
  coords : A × Ω → (ν → ℝ)
  opened : IsOpen domain
  cont : ContinuousOn coords domain
  dense : ∀ a ∈ s, ∀ P : MvPolynomial ν ℝ, P.totalDegree ≤ m → P ≠ 0 →
    ∃ y ∈ μ.support, (a,y) ∈ domain ∧ eval (coords (a,y)) P ≠ 0

variable {s : Set A} {m : ℕ}

def hit (C : OpenChart μ s m ν) (a : A) (K : ℝ) (P : MvPolynomial ν ℝ) (r : ℝ) :=
  {y | (a,y) ∈ C.domain ∧ ‖C.coords (a,y)‖ ≤ K ∧ r ≤ |eval (C.coords (a,y)) P|}

theorem unit_escape (hs : IsCompact s) (C : OpenChart μ s m ν) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ v ∈ sphere (0 : Weights ν m) 1,
      δ ≤ μ.real (hit C a K (polynomial v) δ) := by
  let F (p : (A × Weights ν m) × Ω) := (p.1.1, p.2)
  have cf : Continuous F := (continuous_fst.fst).prodMk continuous_snd
  let g := fun p => ‖C.coords (F p)‖
  let f := fun p => |eval (C.coords (F p)) (polynomial p.1.2)|
  have hw : ∀ u ∈ s ×ˢ sphere (0 : Weights ν m) 1, ∃ y ∈ μ.support,
      F ⁻¹' C.domain ∈ 𝓝 (u, y) ∧ ContinuousAt g (u, y) ∧ ContinuousAt f (u, y) ∧
      0 < f (u, y) := by
    rintro ⟨a,v⟩ ⟨ha,hv⟩
    obtain ⟨hdeg, hne⟩ := unit_data v hv
    obtain ⟨y,hy,hyD,hp⟩ := C.dense a ha _ hdeg hne
    have hy' : F ((a,v),y) ∈ C.domain := hyD
    have h : ContinuousAt (C.coords ∘ F) ((a,v),y) :=
      (C.cont.continuousAt (C.opened.mem_nhds hy')).comp (cf.continuousAt (x := ((a,v),y)))
    refine ⟨y, hy, (C.opened.preimage cf).mem_nhds hyD, h.norm, ?_, abs_pos.mpr hp⟩
    have ct : ContinuousAt (fun p : (A × Weights ν m) × Ω => (p.1.2, C.coords (F p)))
        ((a,v),y) := continuous_fst.snd.continuousAt.prodMk h
    exact (eval_continuous.continuousAt.comp ct).abs
  obtain ⟨K,hK,δ,hd,H⟩ := support_bound (hs.prod (isCompact_sphere _ _))
    (F ⁻¹' C.domain) g f hw
  exact ⟨K,hK,δ,hd,fun a ha v hv => H (a,v) ⟨ha,hv⟩⟩

theorem all_escape (hs : IsCompact s) (C : OpenChart μ s m ν) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ P : MvPolynomial ν ℝ,
     P.totalDegree ≤ m → P ≠ 0 → ∀ y : ν → ℝ, ‖y‖ ≤ K →
      δ ≤ μ.real (hit C a K P (δ * |eval y P|)) := by
  obtain ⟨K,hK,t,ht,hU⟩ := unit_escape hs C
  obtain ⟨L,hL,hb⟩ := anchor_bound (ν := ν) m K
  have lp : 0 < L := by linarith
  have dt := div_pos ht lp
  refine ⟨K,hK,t/L, dt, ?_⟩
  intro a ha P hm hn y hy
  obtain ⟨v,hv,c,hc,he⟩ := normalize_polynomial P hm hn
  have hcy := hb v hv y hy
  rw [he, abs_mul, abs_of_pos hc] at hcy
  have dl : t / L ≤ t := div_le_self ht.le hL
  refine (dl.trans (hU a ha v hv)).trans (measureReal_mono ?_)
  rintro w ⟨hw,hw',h⟩
  refine ⟨hw,hw',?_⟩
  rw [he, abs_mul, abs_of_pos hc] at h
  apply le_of_mul_le_mul_left _ hc
  calc
    c * (t / L * |eval y P|) = t / L * (c * |eval y P|) := by ring
    _ ≤ t / L * L := mul_le_mul_of_nonneg_left hcy dt.le
    _ = t := div_mul_cancel₀ _ lp.ne'
    _ ≤ _ := h

end FlagRecovery.Smooth
