import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import LinearCompression
import SharpBounds
import PriceGeometry
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Data.Matrix.Basis

/-! ### SharpFlow -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! An analytic first integral. The exponential need not commute
with perturbations of the input. Only a scalar multiple of v varies
in its argument. -/

open NormedSpace

variable {U : Type} [NormedRing U] [NormedAlgebra ℝ U]
  [CompleteSpace U]

def flatten (v : U) (φ : U →L[ℝ] ℝ) (Y : U) := Y * exp ((-φ Y) • v)

theorem flatten_analytic (v : U) (φ : U →L[ℝ] ℝ) (Y : U) :
    AnalyticAt ℝ (flatten v φ) Y := by
  have h : AnalyticAt ℝ (fun u => (-φ u) • v) Y :=
    (φ.analyticAt Y).neg.smul analyticAt_const
  exact analyticAt_id.mul ((exp_analytic _).comp h)

theorem flatten_diff (v : U) (φ : U →L[ℝ] ℝ) (Y X : U) :
    fderiv ℝ (flatten v φ) Y X =
      Y * ((-φ X) • (v * exp ((-φ Y) • v))) + X * exp ((-φ Y) • v) := by
  have hg := hasDerivAt_exp_smul_const' v (-φ Y)
  have hf : HasFDerivAt (fun u => -φ u) (-φ) Y := (-φ).hasFDerivAt
  have he := hg.hasFDerivAt.comp Y hf
  have h := (hasFDerivAt_id (𝕜 := ℝ) Y).mul' he
  rw [show flatten v φ = id * ((fun t : ℝ => exp (t • v)) ∘ (fun u => -φ u)) from rfl,
    h.fderiv]
  simp

theorem flatten_at_identity {φ : U →L[ℝ] ℝ} (h : φ 1 = 0) (v X : U) :
    fderiv ℝ (flatten v φ) 1 X = X - φ X • v := by
  rw [flatten_diff]
  simp [h, sub_eq_add_neg, add_comm]

theorem along_flow {v Y : U} {φ : U →L[ℝ] ℝ} (h : φ (Y * v) = 1) :
    fderiv ℝ (flatten v φ) Y (Y * v) = 0 := by
  rw [flatten_diff]
  simp [h, mul_assoc]

end SharpProbe
end

/-! ### SharpTangent -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Realization of an independence family by the differential of an
analytic map. One base point witnesses all the independent sets at
once. The upper bounds are required everywhere on the chart. -/

open Finset
variable {U V : Type} [NormedRing U] [NormedAlgebra ℝ U] {k : ℕ}

def tangent (Z : V → U) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : U → W) (Y : U) (i : V) := fderiv ℝ H Y (Y * Z i)

structure Realizes (Z : V → U) (Ω : Set U) (I : Finset V → Prop)
    (H : U → Fin k → ℝ) : Prop where
  analytic : ∀ Y, AnalyticAt ℝ H Y
  base : ∀ S, I S → Strong (tangent Z H 1) S
  upper : ∀ Y ∈ Ω, ∀ S, Strong (tangent Z H Y) S → I S

variable {Z : V → U} {Ω : Set U} {I : Finset V → Prop} {H : U → Fin k → ℝ}

theorem Realizes.at_base (h : Realizes Z Ω I H) (h₁ : (1 : U) ∈ Ω) :
    Free (Columns.rk (tangent Z H 1)) = I := by
  funext S
  apply propext
  rw [← strong_free]
  exact ⟨h.upper _ h₁ S, h.base S⟩

def chartFamily (Z : V → U) (Ω : Set U) (H : U → Fin k → ℝ) (S : Finset V) : Prop :=
  ∃ Y ∈ Ω, Strong (tangent Z H Y) S

theorem Realizes.on_chart (h : Realizes Z Ω I H) (h₁ : (1 : U) ∈ Ω) :
    chartFamily Z Ω H = I := by
  funext S
  apply propext
  exact ⟨fun ⟨Y, hy, hu⟩ => h.upper Y hy S hu, fun hi => ⟨1, h₁, h.base S hi⟩⟩

variable [FiniteDimensional ℝ U]

theorem tangent_comp (L : U →ₗ[ℝ] (Fin k → ℝ)) (G : U → U)
    (Z : V → U) {Y : U} (h : AnalyticAt ℝ G Y) :
    tangent Z (L ∘ G) Y = L ∘ tangent Z G Y := by
  funext i
  have hh := (L.toContinuousLinearMap.hasFDerivAt (x := G Y)).comp Y
    h.differentiableAt.hasFDerivAt
  unfold tangent
  change fderiv ℝ (L.toContinuousLinearMap ∘ G) Y (Y * Z i) = _
  rw [hh.fderiv]
  rfl

variable [Fintype V]

theorem uniform_realization (hZ : LinearIndependent ℝ Z) (Ω : Set U) (E : Finset V) :
    ∃ H : U → Fin E.card → ℝ, Realizes Z Ω (Uniform E) H := by
  obtain ⟨L, hL⟩ := compress_strong E.card Z
  let H := L.toContinuousLinearMap
  refine ⟨H, H.analyticAt, ?_, fun _ _ _ hs => strong_small hs⟩
  intro S hs
  have he : tangent Z H 1 = L ∘ Z := by
    funext i
    rw [tangent, H.hasFDerivAt.fderiv, one_mul]
    rfl
  rw [he]
  exact hL S hs (strong_of_independent hZ S)

end SharpProbe
end

/-! ### SharpFrame -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The augmented lower triangle. The first column moves the point,
and the remaining columns move the flag. -/

open Finset
open scoped Matrix.Norms.Operator

abbrev Mat (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ

variable {d : ℕ}

def rowIndex : Col d → Fin (d + 1) := Sum.elim Fin.succ (fun x => (hi x).succ)

def colIndex : Col d → Fin (d + 1) := Sum.elim (fun _ => 0) (fun x => (lo x).succ)

theorem below (x : Col d) : colIndex x < rowIndex x := by
  rcases x with a | x
  · exact Fin.succ_pos a
  · exact Fin.succ_lt_succ_iff.mpr (ordered x)

theorem index_unique {x y : Col d} (h : rowIndex x = rowIndex y)
    (g : colIndex x = colIndex y) : x = y := by
  rcases x with a | a <;> rcases y with b | b
  · exact congrArg Sum.inl (Fin.succ_injective _ h)
  · exact ((Fin.succ_ne_zero _) g.symm).elim
  · exact ((Fin.succ_ne_zero _) g).elim
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext
      (Fin.succ_injective _ g) (Fin.succ_injective _ h)))

def direction (x : Col d) : Mat d := Matrix.single (rowIndex x) (colIndex x) 1

def readEntry (x : Col d) : Mat d →ₗ[ℝ] ℝ :=
  Matrix.entryLinearMap ℝ ℝ (rowIndex x) (colIndex x)

theorem evaluate (x y : Col d) :
    readEntry x (direction y) = if y = x then 1 else 0 := by
  rw [readEntry, Matrix.entryLinearMap_apply, direction, Matrix.single_apply]
  by_cases h : y = x
  · simp [h]
  · rw [if_neg h, if_neg (fun e => h (index_unique e.1 e.2))]

theorem directions_independent (d : ℕ) :
    LinearIndependent ℝ (direction (d := d)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h := congrArg (readEntry i) hf
  rw [map_zero, map_sum, sum_eq_single_of_mem i (mem_univ i)] at h
  · simpa [evaluate] using h
  · intro j _ hn
    simp [evaluate, hn]

def cell (d : ℕ) : Set (Mat d) :=
  {Y | (∀ i, Y i i = 1) ∧ ∀ i j, i < j → Y i j = 0}

theorem one_mem (d : ℕ) : (1 : Mat d) ∈ cell d := by
  exact ⟨fun _ => by simp, fun _ _ h => by simp [h.ne]⟩

theorem entry_one {E : Finset (Col d)} {x : Col d} (hx : x ∈ E)
    (hm : ∀ y ∈ E, rowIndex x ≤ rowIndex y) {Y : Mat d} (hY : Y ∈ cell d) :
    readEntry x (Y * ∑ y ∈ E, direction y) = 1 := by
  rw [Finset.mul_sum, map_sum, sum_eq_single_of_mem x hx]
  · simp [readEntry, direction, Matrix.mul_single_apply_same, hY.1]
  intro y hy hn
  rw [readEntry, Matrix.entryLinearMap_apply, direction]
  by_cases he : colIndex x = colIndex y
  · have h : rowIndex x < rowIndex y :=
      lt_of_le_of_ne (hm y hy) (fun e => hn (index_unique e.symm he.symm))
    rw [he, Matrix.mul_single_apply_same, hY.2 _ _ h, zero_mul]
  · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ he _

end SharpProbe
end

/-! ### SharpMissingMap -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The map with one missing basis. -/

open Finset
variable {U V : Type} [NormedRing U] [NormedAlgebra ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U] [Fintype V]
  {Ω : Set U} {E : Finset V} {Z : V → U}

theorem missing_realization (hZ : LinearIndependent ℝ Z) (he : E.Nonempty)
    (φ : U →L[ℝ] ℝ) (hφ : φ 1 = 0)
    (hs : ∀ Y ∈ Ω, φ (Y * ∑ i ∈ E, Z i) = 1) :
    ∃ H : U → Fin E.card → ℝ, Realizes Z Ω (Missing E) H := by
  let v := ∑ i ∈ E, Z i
  let G := flatten v φ
  have hg (Y : U) : AnalyticAt ℝ G Y := flatten_analytic _ _ _
  obtain ⟨L, hL⟩ := compress_strong E.card (tangent Z G 1)
  refine ⟨L ∘ G, fun Y => (L.toContinuousLinearMap.analyticAt _).comp (hg Y), ?_, ?_⟩
  · intro S hS
    rw [tangent_comp L G Z (hg 1)]
    apply hL S hS.1
    have hn : ¬ E ⊆ S := fun h => hS.2 (eq_of_subset_of_card_le h hS.1).symm
    have ht : tangent Z G 1 = (fderiv ℝ G 1).toLinearMap ∘ Z := by
      funext i
      simp [tangent]
    rw [ht]
    exact projected hZ hn _ φ (flatten_at_identity hφ v)
  intro Y hY S hS
  refine ⟨strong_small hS, ?_⟩
  rintro rfl
  apply sum_dependent he _ hS
  rw [tangent_comp L G Z (hg Y)]
  simp only [Function.comp_apply, ← map_sum, tangent, ← Finset.mul_sum]
  rw [show G = flatten v φ from rfl]
  change L (fderiv ℝ (flatten v φ) Y (Y * v)) = 0
  rw [along_flow (hs Y hY), map_zero]

end SharpProbe
end

/-! ### SharpAnalytic -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! One missing basis in the actual augmented matrix coordinates.
Any nonempty set is allowed. No interval or prefix hypothesis is used.
Picking a position in the smallest occupied row supplies a parameter
whose derivative in the chosen direction is one throughout the cell. -/

open Finset
open scoped Matrix.Norms.Operator

variable {d : ℕ} {E : Finset (Col d)}

theorem analytic_pair (he : E.Nonempty) :
    ∃ F G : Mat d → Fin E.card → ℝ,
      Realizes direction (cell d) (Uniform E) F ∧
      Realizes direction (cell d) (Missing E) G := by
  obtain ⟨F, hf⟩ := uniform_realization (directions_independent d) (cell d) E
  refine ⟨F, ?_⟩
  obtain ⟨x, hx, hm⟩ := exists_min_image E rowIndex he
  let φ := (readEntry x).toContinuousLinearMap
  have hφ : φ 1 = 0 := by
    change (1 : Mat d) (rowIndex x) (colIndex x) = 0
    simp [(below x).ne']
  have hs : ∀ Y ∈ cell d, φ (Y * ∑ i ∈ E, direction i) = 1 :=
    fun _ h => entry_one hx hm h
  obtain ⟨G, hg⟩ := missing_realization (directions_independent d) he φ hφ hs
  exact ⟨G, hf, hg⟩

def observed {k : ℕ} (s : Spectrum d) (H : Mat d → Fin k → ℝ) (z : Allowance) :=
  value s.cost (chartFamily direction (cell d) H) z

theorem hide (he : E.Nonempty) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ s : Spectrum d, Limit s.cost E δ) :
    ∃ F G : Mat d → Fin E.card → ℝ,
      (∀ Y, AnalyticAt ℝ F Y ∧ AnalyticAt ℝ G Y) ∧
      chartFamily direction (cell d) F E ∧ ¬ chartFamily direction (cell d) G E ∧
      (∀ S, S ≠ E → (chartFamily direction (cell d) F S ↔
        chartFamily direction (cell d) G S)) ∧
      ∀ (s : Spectrum d) (z : Allowance), ∃ y,
        |y - observed s F z| ≤ δ / 2 ∧ |y - observed s G z| ≤ δ / 2 := by
  obtain ⟨F, G, hf, hg⟩ := analytic_pair he
  have hu := hf.on_chart (one_mem _)
  have hm := hg.on_chart (one_mem _)
  refine ⟨F, G, fun Y => ⟨hf.analytic Y, hg.analytic Y⟩, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact le_rfl
  · rw [hm]
    exact fun h' => h'.2 rfl
  · intro S hs
    rw [hu, hm]
    exact ⟨fun h' => ⟨h', hs⟩, fun h' => h'.1⟩
  intro s z
  obtain ⟨y, h₁, h₂⟩ := (h s).midpoint hd he z
  unfold observed
  rw [hu, hm]
  exact ⟨y, h₂, h₁⟩

end SharpProbe
end

/-! ### SharpHidden -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Exactly which subsets can be queried in the normalized chart.
A nonideal can be made dependent without changing a single value of
the two-price formula, at any spectrum or budget. -/

open Finset
variable {d : ℕ} {E : Finset (Col d)} {δ A B : ℝ}

theorem positive_cut (s : Spectrum d) (ha : 0 ≤ A) (hb : A ≤ B)
    (ht : 0 < δ) (hs : Separates (s.cost.quote A B) E δ) : Accessible E := by
  have hmem {u v : Col d} (h : s.cost.quote A B u ≤ s.cost.quote A B v)
      (hv : v ∈ E) : u ∈ E := by
    by_contra hu
    linarith [hs.1 v hv, hs.2 u hu]
  constructor
  · intro a b hab h
    apply hmem _ h
    unfold Spectrum.cost
    rw [price_point, price_point]
    exact mul_le_mul_of_nonneg_left (s.inc.monotone hab) ha
  · intro x y hu hv h
    apply hmem _ h
    unfold Spectrum.cost
    rw [price_flag, price_flag]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (s.inc.monotone hv) (ha.trans hb))
      (mul_le_mul_of_nonneg_left (s.inc.monotone hu) (ha.trans hb))

theorem forbidden (h : ¬ Accessible E) (s : Spectrum d) : Limit s.cost E 0 := by
  intro a b t ha hb hs
  exact le_of_not_gt fun ht => h (positive_cut s ha hb ht hs)

open scoped Matrix.Norms.Operator

def Obscured (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∃ F G : Mat d → Fin E.card → ℝ,
    (∀ Y, AnalyticAt ℝ F Y ∧ AnalyticAt ℝ G Y) ∧
    chartFamily direction (cell d) F E ∧ ¬ chartFamily direction (cell d) G E ∧
    (∀ S, S ≠ E → (chartFamily direction (cell d) F S ↔
      chartFamily direction (cell d) G S)) ∧
    ∀ (s : Spectrum d) (z : Allowance), ∃ y,
      |y - observed s F z| ≤ ε ∧ |y - observed s G z| ≤ ε

theorem sharp (hd : 2 ≤ d) : Obscured (hard d) (gap d / 2) :=
  hide (hard_nonempty hd) (available hd).pos.le (all_spectra hd)

theorem sharp_flag (hd : 2 ≤ d) : Obscured (hardFlag d) (flagGap d / 2) :=
  hide (hard_flag_nonempty hd) (by unfold flagGap; positivity) (all_flag_spectra hd)

theorem invisible (h : ¬ Accessible E) :
    ∃ F G : Mat d → Fin E.card → ℝ,
      (∀ Y, AnalyticAt ℝ F Y ∧ AnalyticAt ℝ G Y) ∧
      chartFamily direction (cell d) F E ∧ ¬ chartFamily direction (cell d) G E ∧
      ∀ (s : Spectrum d) (z : Allowance), observed s F z = observed s G z := by
  have he : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hn
    · exact (h ⟨by simp, by simp⟩).elim
    exact hn
  obtain ⟨F, G, ha, hf, hg, _, hm⟩ := hide he le_rfl (forbidden h)
  refine ⟨F, G, ha, hf, hg, ?_⟩
  intro s z
  obtain ⟨y, hy, hy'⟩ := hm s z
  rw [abs_le] at hy hy'
  linarith

end SharpProbe
end
