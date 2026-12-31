import Signal.Dimension

/-! # Affine updates and simple triangular entries -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section ScalarCase

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z c : Ω → ℝ} {m F : (Y × A) × ℝ → ℝ} {r : ℝ}

/-- The centre and multiplier are read at the current record and letter. -/
structure Scalar (μ : Measure Ω) (v : Ω → Y) (T : Ω → Ω) (a : Ω → A) (Z : Ω → ℝ) where
  shift : Y × A → ℝ
  ratio : Y × A → ℝ
  cost : Ω → ℝ
  shift_m : Measurable shift
  ratio_m : Measurable ratio
  cost_m : Measurable cost
  finite : Integrable cost μ
  relation : ∀ᵐ x ∂μ, Z x = shift (v x,a x) + ratio (v x,a x) * Z (T x)
  nonzero : ∀ᵐ x ∂μ, ratio (v x,a x) ≠ 0
  control : ∀ᵐ x ∂μ, |ratio (v x,a x)|⁻¹ ≤ exp (cost x)

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ] in
theorem Scalar.tracks (H : Scalar μ v T a Z) :
    ∀ᵐ x ∂μ, Tracks v a T Z H.cost
      (fun z ↦ (z.2-H.shift z.1) / H.ratio z.1) x := by
  filter_upwards [H.relation,H.nonzero,H.control] with x he hn hc
  intro r
  have hh : Z (T x) - (r-H.shift (v x,a x)) / H.ratio (v x,a x) =
      (Z x - r) / H.ratio (v x,a x) := by
    rw [he]
    field_simp
    ring
  rw [hh,abs_div,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem scalar (D : Record μ v T a) (ht : Ergodic T μ) (hz : Measurable Z)
    (H : Scalar μ v T a Z)
    (htape : ∃ G : Y × (ℕ → A) → ℝ, Measurable G ∧ ∀ᵐ x ∂μ, G (v x,tape T a x) = Z x)
    (hnd : ¬∃ d : Y → ℝ, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = Z x) :
    ∃ β : ℝ, 0 < β ∧ ∀ κ : Kernel Y ℝ, IsMarkovKernel κ →
      ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id β (Z x) := by
  let F := fun z : (Y × A) × ℝ ↦
    H.shift (D.push z.1,z.1.2) + H.ratio (D.push z.1,z.1.2) * z.2
  have hF : Measurable F := by
    have hm := D.map_push
    have hs := H.shift_m
    have hr := H.ratio_m
    unfold F
    fun_prop
  have he : ∀ᵐ x ∂μ, Z x = F ((v (T x),a x),Z (T x)) := by
    filter_upwards [D.forward,H.relation] with x hx he
    simp only [F, ← hx, ← he]
  have hm : Measurable (fun z : (Y × A) × ℝ ↦ (z.2-H.shift z.1) / H.ratio z.1) :=
    (measurable_snd.sub (H.shift_m.comp measurable_fst)).div (H.ratio_m.comp measurable_fst)
  obtain ⟨J,hJ,h⟩ := dimension D ht hz hF he hm H.cost_m H.finite H.tracks htape hnd
  let C := max 0 (∫ x, H.cost x ∂μ)
  have hp : 0 ≤ C := le_max_left _ _
  exact ⟨J/(C+1),by positivity,h _ (lt_add_one C)⟩

end ScalarCase

section MatrixStep

open LocalTest.Masked.CutRecovery LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {d : ℕ} {k j : Fin d}

/-- The multiplicative relation reads off one affine scalar without any
constraints on the other free entries of the triangular matrix. -/
theorem read_adjacent {L : Square (Fin d)} {X U : Frame d}
    (h : k.val+1 = j.val) (hl : ∀ i l, i < l → L i l = 0)
    (hu : CutRecovery.Lower U)
    (he : L * U.val = X.val * Matrix.diagonal (fun l ↦ L l l))
    (hk : L k k ≠ 0) :
    X.val j k = L j k / L k k + L j j / L k k * U.val j k := by
  have hne : k ≠ j := by omega
  have h₁ : (L * U.val) j k = L j k + L j j * U.val j k := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ l ∈ ({k,j} : Finset _), L j l * U.val l k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
        rcases lt_or_gt_of_ne hi.1 with he|he
        · rw [hu.left i k he,mul_zero]
        · rw [hl j i (by omega),zero_mul]
      _ = _ := by rw [Finset.sum_pair hne,hu.unit,mul_one]
  rw [he,Matrix.mul_diagonal] at h₁
  field_simp
  linarith

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A}
    {T : Ω → Ω} {X : Ω → Frame d}

/-- One-step normalized lower triangular action. Diagonal entries may have
either sign. Only their log moduli are required to be integrable. -/
structure Triangular (μ : Measure Ω) (v : Ω → Y) (T : Ω → Ω)
    (a : Ω → A) (X : Ω → Frame d) where
  matrix : Y × A → Square (Fin d)
  entries : ∀ i j, Measurable (fun z ↦ matrix z i j)
  lower : ∀ᵐ x ∂μ, ∀ i j, i < j → matrix (v x,a x) i j = 0
  regular : ∀ᵐ x ∂μ, ∀ i, matrix (v x,a x) i i ≠ 0
  finite : ∀ i, Integrable (fun x ↦ log |matrix (v x,a x) i i|) μ
  update : ∀ᵐ x ∂μ, matrix (v x,a x) * (X (T x)).val =
    (X x).val * Matrix.diagonal (fun i ↦ matrix (v x,a x) i i)

def Triangular.adjacent (D : Record μ v T a) (H : Triangular μ v T a X)
    (hx : ∀ᵐ x ∂μ, CutRecovery.Lower (X x))
    (h : k.val+1 = j.val) : Scalar μ v T a (fun x ↦ (X x).val j k) where
  shift z := H.matrix z j k / H.matrix z k k
  ratio z := H.matrix z j j / H.matrix z k k
  cost x := log |H.matrix (v x,a x) k k| - log |H.matrix (v x,a x) j j|
  shift_m := (H.entries j k).div (H.entries k k)
  ratio_m := (H.entries j j).div (H.entries k k)
  cost_m := by
    have hh (i : Fin d) : Measurable (fun x ↦ log |H.matrix (v x,a x) i i|) := by
      simp only [← Real.norm_eq_abs]
      exact ((H.entries i i).comp (D.observable.prodMk D.letter)).norm.log
    exact (hh k).sub (hh j)
  finite := (H.finite k).sub (H.finite j)
  relation := by
    have hx' : ∀ᵐ x ∂μ, CutRecovery.Lower (X (T x)) :=
      ae_of_ae_map D.shift.aemeasurable (by rwa [D.stationary])
    filter_upwards [hx',H.lower,H.regular,H.update] with x hu hl hr he
    exact read_adjacent h hl hu he (hr k)
  nonzero := H.regular.mono fun _ hx ↦ div_ne_zero (hx _) (hx _)
  control := by
    filter_upwards [H.regular] with x hn
    rw [exp_sub,exp_log (abs_pos.mpr (hn k)),exp_log (abs_pos.mpr (hn j)),abs_div,inv_div]

end MatrixStep

end Signal
end
