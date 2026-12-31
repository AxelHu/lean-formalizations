import Triangles.Recovery

/-! # Anisotropic boxes from a shortened triangular product -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Widths

variable {d m n : ℕ} {K U T : Frame d} {c b s z y : Block d} {α g δ β : ℝ}

lemma room (c : Block d) (hd : 0 < δ) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
    ∀ i, |c i| * β ≤ δ/2 := by
  let D := ∑ i, |c i|
  have hn : 0 ≤ D := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hp : 0 < 2*(D+δ) := by positivity
  let β := δ/(2*(D+δ))
  refine ⟨β,div_pos hd hp,(div_lt_one hp).mpr (by linarith only [hn,hd]),?_⟩
  intro i
  have h : |c i| ≤ D := Finset.single_le_sum (f := fun j ↦ |c j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  unfold β
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_right h hd.le,sq_nonneg δ]

lemma compare (hα : 0 < α) (hd : 4*α ≤ δ/2) (hc : ∀ i, |c i| * β ≤ δ/2)
    (hm : m ≤ n) (hl : (1-β)*n ≤ (m:ℝ))
    (ha : 2*scale (3*α) m ≤ scale (4*α) m) (i : Fin d) :
    normAt α m * scale (-c i+α) m * scale α m ≤ width c δ n i := by
  have hn : (m:ℝ) ≤ n := by exact_mod_cast hm
  have ht : c i * ((n:ℝ)-m) ≤ (δ/2)*n := by
    calc
      _ ≤ |c i| * ((n:ℝ)-m) := mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hn)
      _ ≤ |c i| * (β*n) := mul_le_mul_of_nonneg_left (by linarith only [hl]) (abs_nonneg _)
      _ = |c i| * β * n := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg _)
  calc
    _ = 2*scale (3*α) m * scale (-c i) m := by
      unfold normAt
      rw [mul_assoc,mul_assoc,times,times,mul_assoc,times]
      congr 2
      ring
    _ ≤ scale (4*α) m * scale (-c i) m := mul_le_mul_of_nonneg_right ha (pos _ _).le
    _ ≤ _ := by
      rw [times,scale,width,exp_le_exp]
      linarith only [ht, mul_le_mul_of_nonneg_left hn hα.le,
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

end Widths

section Columns

variable {d m n : ℕ} {K U T : Frame d} {c b s z y : Block d} {α g δ β : ℝ}

open Matrix

def column (K : Frame d) (α : ℝ) (m : ℕ) (i : Fin d) : Block d :=
  fun j ↦ K.val j i / normAt α m

def parameter (s z : Block d) (α : ℝ) (m : ℕ) : Block d :=
  fun i ↦ normAt α m * s i * z i

lemma column_unit (h : Bound K.val (normAt α m)) (i : Fin d) :
    ‖column K α m i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [column,Real.norm_eq_abs,abs_div,abs_of_pos (normAt_pos _ _),
    div_le_one (normAt_pos _ _)]
  exact h j i

lemma image (b s z : Block d) (K : Frame d) (α : ℝ) (m : ℕ) :
    b + (K.val * Matrix.diagonal s) *ᵥ z =
      patch b (column K α m) (parameter s z α m) := by
  apply congrArg (b + ·)
  funext i
  rw [mulVec,dotProduct,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal,Pi.smul_apply,smul_eq_mul,column,parameter]
  have hn := (normAt_pos α m).ne'
  field_simp

lemma parameter_bound (h : Sample c α m U K T s b z y)
    (hw : ∀ i, normAt α m * scale (-c i+α) m * scale α m ≤ width c δ n i)
    (i : Fin d) :
    |parameter s z α m i| ≤ width c δ n i := by
  rw [parameter,abs_mul,abs_mul,abs_of_pos (normAt_pos _ _)]
  refine le_trans ?_ (hw i)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.rates.hi i) (normAt_pos _ _).le)
    (h.tail i) (abs_nonneg _) (mul_nonneg (normAt_pos _ _).le (pos _ _).le)

end Columns

section Enclosure

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {q : Rates k} {t g α δ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable {m n : ℕ}

omit [MeasurableSpace A] in
lemma shorter (hm : m ≤ n) {w w' : ℕ → A} (hw : takeWord n w = takeWord n w') :
    takeWord m w = takeWord m w' := by
  funext i
  exact congrFun hw (Fin.castLE hm i)

omit [MeasurableSpace Ξ] [MeasurableSpace Y] in
theorem enclose (D : Form d (Fin m → A)) (hg : Gaps c g)
    (hm : m ≤ n) (ha : axisError d α g m ≤ scale α m)
    (hd : ∀ i, normAt α m * scale (-c i+α) m * scale α m ≤ width c δ n i)
    {G : Set (ℕ → A)} (h : ∀ w ∈ G, Triangles.Fits D f v R X c α (x,w)) (t : ℝ) :
    Enclosed c t δ n v f (takeWord n) (Prod.snd ⁻¹' G) x := by
  intro a
  by_cases h₀ : ∃ w ∈ G, takeWord n w = a
  · obtain ⟨w,hw,hw'⟩ := h₀
    have hs := h w hw
    unfold Triangles.Fits at hs
    refine ⟨D.b (takeWord m w),column (D.K (takeWord m w)) α m,
      column_unit (hs.bounds hg ha).1,?_⟩
    rintro _ ⟨w',⟨hG,he⟩,rfl⟩
    have eq := shorter hm (hw'.trans he.symm)
    have hs' := h w' hG
    unfold Triangles.Fits at hs'
    refine ⟨_,parameter_bound hs' hd,?_⟩
    rw [eq,← image,← hs'.point]
    change dist (f (x,v w')) (f (x,v w')) ≤ _
    rw [dist_self]
    exact (exp_pos _).le
  apply (empty_box c t δ n d).mono
  rintro _ ⟨w,⟨hw,he⟩,rfl⟩
  exact (h₀ ⟨w,hw,he⟩).elim

end Enclosure

end Shorten
end
