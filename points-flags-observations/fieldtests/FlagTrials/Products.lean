import FlagTrials.Tracking

/-! # Reconstructing the refined record and all true products -/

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

section Reading

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {L : Form d (Y × A)}

def link (L : Form d (Y × A)) (F : Ω → Frame d)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) :=
  Join (F x) (L.K (v x,a x)) (F (T x)) (L.s (v x,a x))

lemma turn_m {D : Ω → Block d} (hd : ∀ i, Measurable fun x ↦ D x i)
    (hf : BorelFrame F) : BorelFrame (fun x ↦ turn (D x) (F x)) :=
  times_m (times_m (Nested.axes_m hd) hf) (Nested.axes_m hd).inverse

lemma lift_frame {B : Type*} [MeasurableSpace B] {f : B → Ω}
    (hf : Measurable f) (h : BorelFrame F) : BorelFrame (fun y ↦ F (f y)) :=
  fun i j ↦ (h i j).comp hf

/-- For the forward update first reconstruct the original coarse record. -/
def restore (D : Record μ v T a) (L : Form d (Y × A))
    (y : (Y × View d) × A) : Y × View d :=
  let u := D.push (y.1.1,y.2)
  (u,picture (L.K (u,y.2) * turn (L.s (u,y.2)) (decode y.1.2)))

def advance (D : Record μ v T a) (L : Form d (Y × A))
    (y : (Y × View d) × A) : Y × View d :=
  let r := (y.1.1,y.2)
  (D.pull r,picture (back (L.K r) (L.s r) (decode y.1.2)))

lemma restore_m (D : Record μ v T a) (L : Form d (Y × A)) : Measurable (restore D L) := by
  have hm : Measurable fun y : (Y × View d) × A ↦ D.push (y.1.1,y.2) :=
    D.map_push.comp (measurable_fst.fst.prodMk measurable_snd)
  have hu := hm.prodMk measurable_snd
  exact hm.prodMk (observe_m (times_m (lift_frame hu L.axes)
    (turn_m (fun i ↦ (L.lengths i).comp hu)
      (lift_frame measurable_fst.snd (decode_m d)))))

lemma advance_m (D : Record μ v T a) (L : Form d (Y × A)) : Measurable (advance D L) := by
  have hm : Measurable fun y : (Y × View d) × A ↦ (y.1.1,y.2) :=
    measurable_fst.fst.prodMk measurable_snd
  exact (D.map_pull.comp hm).prodMk (observe_m (back_m (lift_frame hm L.axes)
    (fun i ↦ (L.lengths i).comp hm) (lift_frame measurable_fst.snd (decode_m d))))

def with_flag (D : Record μ v T a) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, link L F v a T x) :
    Record μ (pair v (observe F)) T a where
  observable := D.observable.prodMk (observe_m hF)
  letter := D.letter
  shift := D.shift
  fresh := by
    obtain ⟨Q,hQ,hv,hq⟩ := D.fresh
    letI := hQ
    exact ⟨Q.comap Prod.fst measurable_fst,inferInstance,hv.prodMk (observe_m hF),hq⟩
  push := restore D L
  map_push := restore_m D L
  forward := by
    filter_upwards [h,D.forward] with x hx hv
    simp only [pair,restore,observe,← hv,decode_picture hx.tail,← written hx]
  pull := advance D L
  map_pull := advance_m D L
  backward := by
    filter_upwards [h,D.backward] with x hx hv
    simp only [pair,advance,observe,← hv,decode_picture (output_lower hx),read_back hx]

end Reading

section Products

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {L : Form d (Y × A)}

def plans (D : Record μ v T a) (L : Form d (Y × A)) : Plans d Y A :=
  Triangles.product L D.map_pull

def ratioLog (L : Form d (Y × A)) (v : Ω → Y) (a : Ω → A) (i j : Fin d) (x : Ω) :=
  log |L.s (v x,a x) i| - log |L.s (v x,a x) j|

lemma ratio_m (D : Record μ v T a) (L : Form d (Y × A)) (i j : Fin d) :
    Measurable (ratioLog L v a i j) := by
  have h (r : Fin d) := (continuous_abs.measurable.comp ((L.lengths r).comp
    (D.observable.prodMk D.letter))).log
  exact (h i).sub (h j)

structure Path (D : Record μ v T a) (L : Form d (Y × A)) (F : Ω → Frame d)
    (x : Ω) (n : ℕ) : Prop where
  exactStep : Join (F x) (((plans D L) n).K (past v a T n x)) (F (T^[n] x))
    (widths (plans D L) v a T x n)
  rootLog : ∀ i j : Fin d, log |root (widths (plans D L) v a T x n) i j| =
    Likelihood.score T (ratioLog L v a i j) n x

lemma path_zero (D : Record μ v T a) (h : link L F v a T x) : Path D L F x 0 := by
  constructor
  · have hx : CutRecovery.Lower (F x) := output_lower h
    refine ⟨lower_one,hx,fun i ↦ one_ne_zero,?_⟩
    change (F x).val * Matrix.diagonal (1 : Block d) =
      (1 : Atlas.Square (Fin d)) * Matrix.diagonal (1 : Block d) * (F x).val
    simp
  · intro i j
    change log |root (1 : Block d) i j| = _
    simp [root,unitEntry,Likelihood.score]

lemma path_succ (D : Record μ v T a) (h : link L F v a T x)
    (hv : v (T x) = D.pull (v x,a x)) (hh : Path D L F (T x) n) :
    Path D L F x (n+1) := by
  have hn : nextPair D.pull (past v a T (n+1) x) = past v a T n (T x) := Prod.ext hv.symm rfl
  let r := (v x,a x)
  let w := widths (plans D L) v a T (T x) n
  have hs : widths (plans D L) v a T x (n+1) = L.s r * w := by
    change L.s r * ((plans D L) n).s (nextPair D.pull (past v a T (n+1) x)) = _
    rw [hn]
    rfl
  constructor
  · rw [hs,Function.iterate_succ_apply]
    change Join (F x) (Triangles.compose (L.K r) (L.s r)
      (((plans D L) n).K (nextPair D.pull (past v a T (n+1) x)))) _ _
    rw [hn]
    exact linked h hh.exactStep
  · intro i j
    rw [hs,log_root (s := L.s r * w) (fun i ↦ mul_ne_zero (h.nz i) (hh.exactStep.nz i)),
      Likelihood.score_succ,← hh.rootLog,log_root hh.exactStep.nz]
    simp only [Pi.mul_apply,abs_mul,ratioLog,r,w]
    rw [log_mul (abs_ne_zero.mpr (h.nz i)) (abs_ne_zero.mpr (hh.exactStep.nz i)),
      log_mul (abs_ne_zero.mpr (h.nz j)) (abs_ne_zero.mpr (hh.exactStep.nz j))]
    ring

theorem paths [IsProbabilityMeasure μ] (D : Record μ v T a) (h : ∀ᵐ x ∂μ, link L F v a T x) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, Path D L F x n := by
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => exact h.mono fun _ hx ↦ path_zero D hx
  | succ n ih =>
    have hp : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
    filter_upwards [h,D.backward,hp.quasiMeasurePreserving.ae ih] with x hx hv hi
    exact path_succ D hx hv hi

end Products

end FlagTrials
end
