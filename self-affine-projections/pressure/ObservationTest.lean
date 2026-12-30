import BlockCoordinates

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

/-- z is the reciprocal of the scalar growth factor. -/
def ends (z : R) (I F : Stream C d → R) (j : ℕ) (x : Stream C d) :=
  z^j * (I x * F x)

def observed (z : R) (I F : Stream C d → R) (w : Stream C d → ℕ → ℕ → R)
    (j : ℕ) (x : Stream C d) :=
  ends z I F j x * product (w x) 0 j

structure EndsAt (I F : Stream C d → R) (j l : ℕ) (D : ℝ) : Prop where
  start : inside 0 l I
  finalW : inside (j-l) (j+l) F
  startBound : ∀ x, ‖I x‖ ≤ D
  finalBound : ∀ x, ‖F x‖ ≤ D
  nonneg : 0 ≤ D

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem ends_read (h : EndsAt I F j l D) (z : R) (c : C) :
    ∃ s : Finset ℕ, s.card ≤ 3*l ∧ Reads (symbols d j c) s (ends z I F j) := by
  let a := (Ico 0 l).image (reverseAt j)
  let b := (Ico (j-l) (j+l)).image (reverseAt j)
  refine ⟨a ∪ b, ?_, ?_⟩
  · refine (card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  intro x y he
  have hI := read_by_sites h.start c j x y (fun i hi => he i (mem_union_left _ hi))
  have hF := read_by_sites h.finalW c j x y (fun i hi => he i (mem_union_right _ hi))
  rw [ends, ends, hI, hF]

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem ends_bound (h : EndsAt I F j l D) (hz : ‖z‖ ≤ J) (x : Stream C d) :
    ‖ends z I F j x‖ ≤ J ^ j * (D * D) := by
  rw [ends, norm_mul, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (mul_le_mul (h.startBound x) (h.finalBound x) (norm_nonneg _) h.nonneg)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans hz) _)

def obsError (L : Rates) (j k l c : ℕ) (J D e : ℝ) :=
  projectionError L j (3*l) k c (J ^ j * (D*D)) e

variable {Y : Type*} [SeminormedAddCommGroup Y] {T : (Stream C d → R) →+ Y}

theorem obs_test (hw : WindowLaw row L w c N) (hj : j ≤ N)
    (h : EndsAt I F j l D) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (test : Tests (gap row m T) (symbols d j c) (3*l+k) e)
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw row) f) :
    ‖T (observed z I F w j) - T (cond row m (observed z I F w j))‖ ≤
      obsError L j k l (Fintype.card C) J D e := by
  obtain ⟨s, hs, read⟩ := ends_read h z c
  have hw0 := hw 0 j (by omega)
  rw [Nat.zero_add] at hw0
  haveI : Nonempty C := ⟨c⟩
  have bd := mul_nonneg (pow_nonneg ((norm_nonneg _).trans hz) j) (mul_self_nonneg D)
  exact product_test hw0 (symbols_independent _ _ _) hj
    bd (ends_bound h hz) hs read he test (gap_norm row m hT)

end Scan

end FlagRecovery.Pressure
