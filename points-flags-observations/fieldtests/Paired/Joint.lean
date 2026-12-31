import Paired.Affine
import Paired.Moment

/-! # Synchronizing points and normal lines -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Simultaneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {W : Type u} [MeasurableSpace W]
    {p : Measure W} {μ : Measure X} {Y : X → ℝ} {a C c d L : ℝ}
    {z n : X → E} {b : Motion p μ Y a C}

def misses (n : X → E) (b : Motion p μ Y a C) (δ : ℝ) (x : X) :=
  {u : W × X | δ < nearLine (n (b.step u)) (n (b.step (u.1,x)))}

variable [IsProbabilityMeasure p] [IsProbabilityMeasure μ]

omit [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma misses_meas (b : Motion p μ Y a C) (hn : Measurable n) (δ : ℝ) (x : X) :
    MeasurableSet (misses n b δ x) := by
  letI := FiniteDimensional.proper ℝ E
  have hf := hn.comp b.law.measurable
  have hg : Measurable (fun u : W × X ↦ n (b.step (u.1,x))) :=
    hf.comp (measurable_fst.prodMk measurable_const)
  exact measurableSet_lt measurable_const ((hf.sub hg).norm.min (hf.add hg).norm)

namespace Affine
variable (h : Affine b z n)

omit [BorelSpace E] [BorelSpace (Endo E)]
    [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma point_gap (x y : X) (w : W) :
    ‖z (b.step (w,y))-z (b.step (w,x))‖ ≤ ‖h.A w‖*(‖z y‖+‖z x‖) := by
  rw [h.point,h.point,add_sub_add_right_eq_sub,← map_sub]
  exact ((h.A w).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _))

theorem simultaneous (s : Drift μ Y) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    {K M δ : ℝ} (hL : L ≤ K) (hδ : 0 < δ)
    (hs : δ*(M+M)+δ*(1+M) ≤ d)
    (hm : ∀ x, Y x ≤ K → ‖z x‖ ≤ M)
    (ht : μ.real {x | K < Y x} ≤ c/32)
    (ha : p.real {w | δ < ‖h.A w‖} ≤ c/32)
    (hg : ∀ x, (p.prod μ).real (misses n b δ x) ≤ c/32) :
    Nonempty (Joint b (normalValue z n) c d L) := by
  letI := FiniteDimensional.proper ℝ E
  let U := {x | K < Y x}
  let V := {w | δ < ‖h.A w‖}
  let J := Prod.snd ⁻¹' U ∪ b.step ⁻¹' U ∪ Prod.fst ⁻¹' V
  have hU : MeasurableSet U := measurableSet_lt measurable_const s.meas
  have hV : MeasurableSet V := measurableSet_lt measurable_const h.mA.norm
  have hJ : MeasurableSet J := ((hU.preimage measurable_snd).union
    (hU.preimage b.law.measurable)).union (hV.preimage measurable_fst)
  refine ⟨fun x ↦ if Y x ≤ L then J ∪ misses n b δ x else univ,
    ?_,?_,?_⟩
  · intro x
    dsimp only
    split
    · exact hJ.union (misses_meas b hn _ x)
    · exact MeasurableSet.univ
  · intro x hx
    simp only [if_pos hx]
    exact four_errors _ _ _ _
      ((measurePreserving_snd.measureReal_preimage hU.nullMeasurableSet).trans_le ht)
      ((b.law.measureReal_preimage hU.nullMeasurableSet).trans_le ht)
      ((measurePreserving_fst.measureReal_preimage hV.nullMeasurableSet).trans_le ha)
      (hg x)
  · intro x u he F hF
    dsimp only at he
    split at he
    next hx =>
      simp only [J,mem_union,mem_preimage,U,V,misses,mem_setOf_eq,not_or,not_lt] at he
      obtain ⟨⟨⟨hy,hz⟩,hA⟩,hd⟩ := he
      apply (incidence_compare F _ _ _ _ (hu _) hF).trans
      refine add_le_add le_rfl (le_trans (add_le_add ?_ ?_) hs)
      · exact (h.point_gap x u.2 u.1).trans
          (mul_le_mul hA (add_le_add (hm _ hy) (hm x (hx.trans hL)))
            (by positivity) hδ.le)
      · exact mul_le_mul hd (add_le_add le_rfl (hm _ hz)) (by positivity) hδ.le
    next => exact False.elim (he (mem_univ u))

end Affine

end Simultaneous

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {s a C : ℝ}
    {ι : Type*} {W : ι → Type u} [∀ i, MeasurableSpace (W i)]
    {p : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (p i)]

def weight (z : X → E) (s : ℝ) (x : X) := ‖z x‖^s

/-- Equation (8.21) with no stationarity moment or concentration rate assumed.
The contraction and the estimate on normal lines hold at the same length. -/
theorem normal (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hs : 0 < s) (ha : a < 1) (hC : 0 ≤ C)
    (span : ∀ F, (∀ᵐ x ∂μ, incidence F (z x) (n x) = 0) → F = 0)
    (blocks : ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ i, ∃ b : Motion (p i) μ (weight z s) a C, ∃ h : Affine b z n,
        (p i).real {w | δ < ‖h.A w‖} ≤ ε ∧
        ∀ x, ((p i).prod μ).real (misses n b δ x) ≤ ε) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ F : Field E, ‖F‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x | incidence F (z x) (n x) ≤ t} ≤ K * t^β := by
  have hy : Drift μ (weight z s) := by
    obtain ⟨_,b,_⟩ := blocks 1 1 zero_lt_one zero_lt_one
    have hm : Measurable (weight z s) := hz.norm.pow_const s
    have hp : ∀ x, 0 ≤ weight z s x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    exact ⟨hm,hp,(b.stationary_moment ha hC hm hp).1⟩
  suffices H : Power μ (onUnit (normalValue z n)) by
    obtain ⟨β,K,hβ,hK,h⟩ := H
    exact ⟨β,K,hβ,hK,fun F hF ↦ h ⟨F,hF⟩⟩
  apply uniform (p := p) (normal_obs hz hn) hy ha hC
  · exact fun F hF h ↦ hF (span F h)
  intro c d L hc _ hd hL
  obtain ⟨K,hK,ht⟩ := tail_threshold hy hL (show 0 < c/32 by positivity)
  have hk := hL.trans hK
  have hm : ∀ x, weight z s x ≤ K → ‖z x‖ ≤ K ^ s⁻¹ := fun x ↦
    (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hk hs).mpr
  obtain ⟨δ,hδ,hs'⟩ := accuracy (Real.rpow_nonneg hk s⁻¹) hd
  obtain ⟨i,b,h,ha',hg⟩ := blocks δ (c/32) hδ (by positivity)
  exact ⟨i,b,⟨h.change hu⟩,h.simultaneous hy hn hu hK hδ hs' hm ht ha' hg⟩

end Normal

end Paired
end
