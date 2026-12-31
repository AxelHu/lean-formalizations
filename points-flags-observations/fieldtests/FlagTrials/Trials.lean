import ChartMove.Example

/-! # Borel flag reports and their predictable trials -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Decode

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

abbrev View (d : ℕ) := Fin d → Block d

def observe (F : Ω → Frame d) : Ω → View d := fun x ↦ picture (F x)

lemma observe_m (hF : BorelFrame F) : Measurable (observe F) :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦ hF i j

def inside (z : View d) := ChartMove.up d (Matrix.of z) = 1

lemma inside_m (d : ℕ) : MeasurableSet {z : View d | inside z} := by
  have hm (i j : Fin d) :
      MeasurableSet {z : View d | ChartMove.up d (Matrix.of z) i j = (1 : ChartMove.Mat d) i j} := by
    simp only [ChartMove.up_at,Matrix.of_apply]
    apply measurableSet_eq_fun _ measurable_const
    by_cases h : i ≤ j
    · simp only [if_pos h]
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    · simp only [if_neg h]
      exact measurable_const
  convert MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (hm i)) using 1
  ext z
  simp only [mem_setOf_eq,mem_iInter,inside]
  exact ⟨fun h i j ↦ by rw [h],Matrix.ext⟩

def decode (z : View d) : Frame d :=
  if h : inside z then (ChartMove.unit_lower (A := Matrix.of z) h).unit else 1

lemma decode_m (d : ℕ) : BorelFrame (decode (d := d)) := by
  intro i j
  have ht : (fun z : View d ↦ (decode z).val i j) =
      (fun z ↦ if inside z then z i j else (1 : ChartMove.Mat d) i j) := by
    funext z
    unfold decode
    split <;> rfl
  rw [ht]
  exact Measurable.ite (inside_m d) ((measurable_pi_apply j).comp
    (measurable_pi_apply i)) measurable_const

@[simp] lemma decode_picture (hx : CutRecovery.Lower X) : decode (picture X) = X := by
  have hz : inside (picture X) := ChartMove.up_lower hx
  rw [decode,dif_pos hz]
  exact Units.ext rfl

end Decode

section Trials

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

abbrev Plans (d : ℕ) (Y A : Type*) [MeasurableSpace Y] [MeasurableSpace A] :=
  ∀ j : ℕ, Triangles.Form d (History Y A j)

variable {P : Plans d Y A}

def report (F : Ω → Frame d) (s : Block d) := fun x ↦ FlagTiles.mesh s (F x)

lemma report_m (hF : BorelFrame F) (s : Block d) : Measurable (report F s) :=
  mesh_m (D := fun _ ↦ s) (fun _ ↦ measurable_const) hF

def trial (P : Plans d Y A) (hF : BorelFrame F) (s : Block d) (i k : ℕ) :
    Panel Ω Y A (View d) (FlagTiles.Label d) where
  start := i
  span := k
  label := report F s
  label_m := report_m hF s
  guess u j y := FlagTiles.estimate ((P j).K y) ((P j).s y) s u
  guess_m u j := observe_m (back_m (P j).axes (P j).lengths
    (G := fun _ ↦ anchor s u) (fun _ _ ↦ measurable_const))

lemma readable (P : Plans d Y A) (hF : BorelFrame F) (s : Block d) (k : ℕ)
    (h : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) :
    (trial P hF s 0 k).readable μ v (observe F) a T := by
  refine ⟨fun r ↦ report decode s r.1.2, (report_m (decode_m d) s).comp
    (measurable_snd.comp measurable_fst),?_⟩
  filter_upwards [h] with x hx
  change FlagTiles.mesh s (decode (picture (F x))) = FlagTiles.mesh s (F x)
  rw [decode_picture hx]

def menuAt (P : Plans d Y A) (hF : BorelFrame F) (s : Block d) (n : ℕ) :=
  fun k : Fin (n+1) ↦ trial P hF s 0 k

lemma available (P : Plans d Y A) (hF : BorelFrame F) (s : Block d) (hk : k ≤ n)
    (h : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) :
    Available (menuAt P hF s n) μ v (observe F) a T 0 k (report F s) :=
  ⟨⟨k,Nat.lt_succ_of_le hk⟩,rfl,zero_add k,rfl,readable P hF s k h⟩

lemma traces (hF : BorelFrame F)
    (h : (trial P hF s 0 n).miss v (observe F) a T x ≤ b) :
    Traces (menuAt P hF s n) v (observe F) a T x 0 n (report F s) b :=
  ⟨Fin.last n,rfl,zero_add n,rfl,h⟩

end Trials

end FlagTrials
end
