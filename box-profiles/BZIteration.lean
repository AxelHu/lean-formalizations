import BZTree

/-! # Telescoping the cap inequality throughout a tree -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

namespace Tree

variable {ι : Type} [Fintype ι] [Nonempty ι] (T : Tree ι)

omit [Fintype ι] [Nonempty ι] in
theorem onLeaves_imp {P Q : ℝ → Prop} (h : T.onLeaves P)
    (f : ∀ z, P z → Q z) : T.onLeaves Q := by
  induction T with
  | tip x => exact f x h
  | fork x kids ih => exact fun i => ih i (h i)

theorem iterate_dip (a : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (m : ℕ) :
    caps δ m (dip a T.start) ≤
      T.readout (fun z => caps δ m (dip a z)) + m*T.cost loss +
        2 * (Fintype.card ι:ℝ) * T.cost travel := by
  induction T with
  | tip x => simp [start, cost, readout]
  | fork x kids ih =>
    have h := dip_step a x (fun i => (kids i).start) hd m
    have u := avg_mono ih
    rw [avg_add,avg_add,avg_scale,avg_scale] at u
    rw [start]
    simp only [readout,cost]
    linarith

theorem dist_estimate (a : ℝ) :
    T.readout (fun z => |z-a|) ≤ |T.start-a| + T.cost travel := by
  induction T generalizing a with
  | tip x => simp [start,readout,cost]
  | fork x kids ih =>
    have h := avg_mono fun i => ih i a
    have u := avg_mono (fun i => abs_sub_le (kids i).start x a)
    rw [avg_add,avg_const] at u
    rw [avg_add] at h
    rw [start]
    simp only [readout,cost,travel]
    linarith

theorem final_travel : T.readout (fun z => |z-T.start|) ≤ T.cost travel := by
  simpa using T.dist_estimate T.start

theorem recover {δ : ℝ} (hd : 0 ≤ δ) (m : ℕ) :
    m*δ - T.readout (fun z => caps δ m (dip (T.start+δ) z)) ≤
      m*T.cost loss + 2 * (Fintype.card ι:ℝ) * T.cost travel := by
  have h := T.iterate_dip (T.start+δ) hd m
  have eq : dip (T.start+δ) T.start = δ := by simp [dip, max_eq_left hd]
  rw [eq,caps_tiny hd le_rfl] at h
  linarith

end Tree

end BoxRank
