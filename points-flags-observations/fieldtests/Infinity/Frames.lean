import Infinity.Factors
import Typical.Frames

/-! # Affine points and the associated homogeneous frames -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity
open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

section Homogeneous

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A} {d n : ℕ}
  {P : A → Basis (Fin (d+1))}

abbrev Space (d : ℕ) := Fin d → ℝ

def point (x : Space d) : Space (d+1) := Fin.cons 1 x

def embed (x : Space d) (L : Square (Fin d)) : Square (Fin (d+1)) :=
  Matrix.of fun i j =>
    Fin.cases (coord (0 : Fin (d+1)) j) (fun a => Fin.cases (x a) (L a) j) i

@[simp] theorem point_zero (x : Space d) : point x 0 = 1 := by simp [point]

@[simp] theorem point_succ (x : Space d) (i : Fin d) : point x i.succ = x i := by simp [point]

theorem point_injective : Function.Injective (point (d := d)) := by
  intro x y h
  funext i
  simpa using congrFun h i.succ

@[simp] theorem head_left (x : Space d) (L : Square (Fin d)) : embed x L 0 0 = 1 := by
  simp [embed,at_coord]

@[simp] theorem head_right (x : Space d) (L : Square (Fin d)) (j : Fin d) :
    embed x L 0 j.succ = 0 := by simp [embed,at_coord]

@[simp] theorem translation (x : Space d) (L : Square (Fin d)) (i : Fin d) :
    embed x L i.succ 0 = x i := by simp [embed]

@[simp] theorem linear_entry (x : Space d) (L : Square (Fin d)) (i j : Fin d) :
    embed x L i.succ j.succ = L i j := by simp [embed]

theorem compose (x y : Space d) (L N : Square (Fin d)) :
    embed x L * embed y N = embed (x + L *ᵥ y) (L * N) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,mulVec,dotProduct]

theorem identity (d : ℕ) : embed (0 : Space d) 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply]
  exact Ne.symm (Fin.succ_ne_zero _)

/-- The affine frame with first column the observed point and
remaining columns given by a direction frame at infinity. -/
def frame (x : Space d) (R : Basis (Fin d)) : Basis (Fin (d+1)) where
  val := embed x R.val
  inv := embed (-((R⁻¹ : Basis _).val *ᵥ x)) (R⁻¹ : Basis _).val
  val_inv := by
    rw [compose,mulVec_neg,mulVec_mulVec,← Units.val_mul,mul_inv_cancel,
      Units.val_one,one_mulVec,add_neg_cancel,identity]
  inv_val := by
    rw [compose,← Units.val_mul,inv_mul_cancel,Units.val_one,neg_add_cancel,identity]

end Homogeneous

section Motion

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A} {d n : ℕ}
  {P : A → Basis (Fin (d+1))}

variable {M : Square (Fin (d+1))} {f : Space d → Space d}

theorem affine_entries (h : ∀ x, M *ᵥ point x = point (f x)) :
    M = embed (f 0) (linear M) := by
  have h₁ (i : Fin (d+1)) : M i 0 = point (f 0) i := by
    simpa [mulVec,dotProduct,Fin.sum_univ_succ] using congrFun (h 0) i
  have h₂ (j : Fin d) : M 0 j.succ = 0 := by
    have hh := congrFun (h (Pi.single j 1)) 0
    simpa [mulVec,dotProduct,Fin.sum_univ_succ,h₁,Pi.single_apply] using hh
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h₁,h₂,linear]

theorem affine_row (h : ∀ x, M *ᵥ point x = point (f x)) :
    coord 0 ᵥ* M = coord 0 := by
  rw [affine_entries h]
  funext i
  simp [coord,embed]

theorem affine_action (h : ∀ x, M *ᵥ point x = point (f x)) (x : Space d) :
    f x = f 0 + linear M *ᵥ x := by
  funext i
  have hh := congrFun (h x) i.succ
  rw [affine_entries h] at hh
  simpa [mulVec,dotProduct,Fin.sum_univ_succ] using hh.symm

theorem lift_triangle (h : ∀ x, M *ᵥ point x = point (f x))
    (x : Space d) {R S : Basis (Fin d)}
    (hu : Upper ((R⁻¹ : Basis _).val * linear M * S.val)) :
    Upper (((frame (f x) R)⁻¹ : Basis _).val * M * (frame x S).val) := by
  have he : ((frame (f x) R)⁻¹ : Basis _).val * M * (frame x S).val =
      embed 0 ((R⁻¹ : Basis _).val * linear M * S.val) := by
    rw [Matrix.mul_assoc]
    change embed _ _ * (M * embed x S.val) = _
    conv_lhs => rhs; lhs; rw [affine_entries h]
    rw [compose,← affine_action h,compose,neg_add_cancel,Matrix.mul_assoc]
  rw [he]
  intro i j hij
  cases i using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => rw [linear_entry]; exact hu _ _ (Fin.succ_lt_succ_iff.mp hij)

end Motion

section Observations

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A} {d n : ℕ}
  {P : A → Basis (Fin (d+1))}

theorem distance_point (x y : Space d) : dist x y = ‖point x - point y‖ := by
  rw [← dist_eq_norm]
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    simpa only [point_succ] using dist_le_pi_dist (point x) (point y) i.succ
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa using dist_le_pi_dist x y i

theorem origin (d : ℕ) : point (0 : Space d) = Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp

theorem frame_meas {X : Type*} [MeasurableSpace X] {v : X → Space d}
    {F : X → Basis (Fin d)} (hv : Measurable v) (hf : BorelFrame F) :
    BorelFrame fun w => frame (v w) (F w) := by
  intro i j
  change Measurable fun w => embed (v w) (F w).val i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [head_left,head_right,translation,linear_entry]
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_pi_apply _).comp hv
  exact hf _ _

theorem lifted_core {f : A → Space d → Space d}
    (ha : ∀ a x, (P a).val *ᵥ point x = point (f a x))
    (hi : Irred p (fun a => linear (P a).val))
    (hn : ∀ x, ¬ ∀ᵐ a ∂p, f a x = x) : AffineCore p P 0 := by
  refine affine_core (ae_of_all _ fun a => affine_row (ha a)) hi ?_
  intro z hz hs
  have he : point (z ∘ Fin.succ) = z := by
    funext i
    cases i using Fin.cases <;> simp [hz]
  apply hn (z ∘ Fin.succ)
  filter_upwards [hs] with a h
  apply point_injective
  rw [← ha,he,h]

end Observations

section Levels

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A} {d n : ℕ}
  {P : A → Basis (Fin (d+1))}

theorem all_levels (h : AffineCore p P 0)
    (hir : ∀ k, Irred p (fun a => compound k (linear (P a).val)))
    (i : Fin (d+1)) : Factors p P 0 (level i) := by
  have hl : 0 < level i := by
    apply Finset.card_pos.mpr
    exact ⟨i,by simp⟩
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [he]
  exact factors h.row (hir _) (hir _)

theorem full_frame {X : Type*} (h : AffineCore p P 0)
    (hir : ∀ k, Irred p (fun a => compound k (linear (P a).val)))
    (v : X → Space d) (F : X → Basis (Fin d)) (i : Fin (d+1)) :
    FullOn p (fun a => compound (level i) (P a).val)
      (fun w => plucker (frame (v w) (F w)) (initial i)) := by
  have h₀ : (0 : Fin (d+1)) ∈ (initial i).val := (initial_mem _ _).mpr (Fin.zero_le _)
  exact h.extends (all_levels h hir i) h₀ _ (fun w => head_left (v w) (F w).val)

end Levels

end LocalTest.Masked.Infinity
end
