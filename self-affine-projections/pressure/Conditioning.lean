import Expectation

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


abbrev Stream (C : Type*) (d : ℕ) := Fin d → C

def splice {C : Type*} {d : ℕ} (m : ℕ) (x y : Stream C d) : Stream C d :=
  fun i => if m ≤ i.val then y i else x i

def past {C Y : Type*} {d : ℕ} (m : ℕ) (f : Stream C d → Y) :=
  ∀ x y, f (splice m x y) = f x

def future {C Y : Type*} {d : ℕ} (m : ℕ) (f : Stream C d → Y) :=
  ∀ x y, f (splice m x y) = f y

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R] {d : ℕ}
  (row : Fin d → Law C)

def cond (m : ℕ) : (Stream C d → R) →+ (Stream C d → R) where
  toFun f x := mean (productLaw row) fun y => f (splice m x y)
  map_zero' := by funext x; simp [mean]
  map_add' f g := by funext x; simp [mean, smul_add, sum_add_distrib]

theorem cond_eval (m : ℕ) (f : Stream C d → R) (x : Stream C d) :
    cond row m f x = mean (productLaw row) fun y => f (splice m x y) := rfl

omit [Fintype C] in
theorem splice_exchange (m : ℕ) (x y : Stream C d) :
    exchange (univ.filter fun i : Fin d => m ≤ i.val) (x,y) =
      (splice m x y, splice m y x) := by
  unfold splice
  simp [exchange]

theorem preserve (m : ℕ) (f : Stream C d → R) :
    mean (productLaw row) (cond row m f) = mean (productLaw row) f := by
  have h := exchange_mean row (univ.filter fun i : Fin d => m ≤ i.val)
    (fun z => f z.1)
  simp only [splice_exchange, mean_const] at h
  exact h.symm

theorem cond_l1 (m : ℕ) (f : Stream C d → R) :
    l1 (productLaw row) (cond row m f) ≤ l1 (productLaw row) f := by
  have h := preserve row m (fun x => ‖f x‖)
  rw [real_mean, real_mean] at h
  refine le_trans ?_ h.le
  exact avg_le _ fun x => mean_norm (productLaw row) (fun y => f (splice m x y))

theorem cond_past {m : ℕ} {f : Stream C d → R} (hf : past m f) :
    cond row m f = f := by
  funext x
  simp only [cond_eval, hf x, mean_const]

theorem cond_times {m : ℕ} {f : Stream C d → R} (hf : past m f)
    (g : Stream C d → R) (x : Stream C d) :
    cond row m (fun y => f y * g y) x = f x * cond row m g x := by
  simp only [cond_eval, hf x, mean_mul]

/-- After fixing the first m sites, a factor reading only positions
    at or after v is still independent of one that stops before v. -/
theorem separate {m v : ℕ} (h : m ≤ v) {f g : Stream C d → R}
    (hf : past v f) (hg : future v g) (x : Stream C d) :
    cond row m (fun y => f y * g y) x =
      cond row m f x * mean (productLaw row) g := by
  have keep (y z : Stream C d) :
      splice m x (splice v y z) = splice v (splice m x y) z := by
    funext i
    simp only [splice]
    split_ifs <;> first | rfl | omega
  have eq := exchange_mean row (univ.filter fun i : Fin d => v ≤ i.val)
    (fun p => f (splice m x p.1) * g (splice m x p.1))
  simp only [splice_exchange, mean_const, keep, hf _ _, hg _ _, mean_mul,
    mean_mul_right] at eq
  exact eq

variable {Y : Type*} [SeminormedAddCommGroup Y]

def gap (m : ℕ) (T : (Stream C d → R) →+ Y) :=
  T - T.comp (cond row m)

theorem gap_norm (m : ℕ) {T : (Stream C d → R) →+ Y}
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw row) f) (f : Stream C d → R) :
    ‖gap row m T f‖ ≤ 2 * l1 (productLaw row) f := by
  rw [two_mul]
  exact (norm_sub_le (T f) (T (cond row m f))).trans
    (add_le_add (hT _) ((hT _).trans (cond_l1 row _ _)))

end Sample

end FlagRecovery.Pressure
