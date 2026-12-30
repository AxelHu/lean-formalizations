import ReplaceTerminal

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

def baseline (row : Fin d → Law C) (z b : R) (I : Stream C d → R)
    (w : Stream C d → ℕ → ℕ → R) (N m t : ℕ) :=
  ∑ i : Fin (N+1), ∑ r : Fin (N+1), replacement row z b I w N m t i.val r.val

def cutError (L : Rates) (N t : ℕ) (J D e : ℝ) :=
  ((N : ℝ) + 1) ^ 2 * oneError L N t J D e

theorem cond_distance (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (h : EndsAt I F j l D) (hj : j ≤ N) (hl : l ≤ m) (ht : m+t+l ≤ j)
    (ht' : 0 < t) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (tail : TailEstimate row z b F w m t j e) :
    l1 (productLaw row) (cond row m (observed z I F w j) -
      baseline row z b I w N m t) ≤ cutError L N t J D e := by
  let f := fun i r : Fin (N+1) =>
    cond row m (bridge z I F w N m j i.val r.val) -
    replacement row z b I w N m t i.val r.val
  have eq : cond row m (observed z I F w j) - baseline row z b I w N m t =
      fun x => ∑ i, ∑ r, f i r x := by
    rw [cut_expansion z I F w (by omega : m < j) hj, baseline]
    funext x
    simp only [map_sum, ← sum_sub_distrib, sum_apply, f, Pi.sub_apply]
  rw [eq]
  let P := productLaw row
  have hb (i : Fin (N+1)) :
      l1 P (fun x => ∑ r, f i r x) ≤ ∑ _ : Fin (N+1), oneError L N t J D e := by
    refine (l1_sum P univ (f i)).trans ?_
    exact sum_le_sum fun r _ => replace_bound hw hs h hj hl ht ht' hJ hz he tail i r
  refine (l1_sum P univ (fun i x => ∑ r, f i r x)).trans
    ((sum_le_sum (fun i _ => hb i)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, cutError]
  ring

variable {Y : Type*} [SeminormedAddCommGroup Y] {T : (Stream C d → R) →+ Y}
  {δ : ℝ}

def fullError (L : Rates) (N t j k l c : ℕ) (J D e δ : ℝ) :=
  obsError L j k l c J D δ + cutError L N t J D e

theorem observed_distance (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (h : EndsAt I F j l D) (hj : j ≤ N) (hl : l ≤ m) (ht : m+t+l ≤ j)
    (ht' : 0 < t) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (tail : TailEstimate row z b F w m t j e) (hδ : 0 ≤ δ)
    (test : Tests (gap row m T) (symbols d j c) (3*l+k) δ)
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw row) f) :
    ‖T (observed z I F w j) - T (baseline row z b I w N m t)‖ ≤
      fullError L N t j k l (Fintype.card C) J D e δ := by
  have hproj := obs_test hw hj h hz hδ test hT
  have hcut := (hT _).trans (cond_distance hw hs h hj hl ht ht' hJ hz he tail)
  rw [map_sub] at hcut
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hproj hcut)

/-- One terminal value b, one prefix, one test map. The end functions
    are allowed to shift. The two actual terminal expectations need
    only be close to b, with a common error e. -/
theorem adjacent (hw : WindowLaw row L w c (n+1)) (hs : L.speed ≤ 1)
    (F : ℕ → Stream C d → R) (h : ∀ j, n ≤ j → j ≤ n+1 → EndsAt I (F j) j l D)
    (hl : l ≤ m) (ht : m+t+l ≤ n) (ht' : 0 < t)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (tail : ∀ j, n ≤ j → j ≤ n+1 → TailEstimate row z b (F j) w m t j e)
    (hδ : 0 ≤ δ)
    (test : ∀ j, n ≤ j → j ≤ n+1 → Tests (gap row m T) (symbols d j c) (3*l+k) δ)
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw row) f) :
    ‖T (observed z I (F (n+1)) w (n+1)) - T (observed z I (F n) w n)‖ ≤
      fullError L (n+1) t (n+1) k l (Fintype.card C) J D e δ +
      fullError L (n+1) t n k l (Fintype.card C) J D e δ := by
  have bd (j : ℕ) (lo : n ≤ j) (hi : j ≤ n+1) :=
    observed_distance hw hs (h j lo hi) hi hl (show m+t+l ≤ j by omega)
      ht' hJ hz he (tail j lo hi) hδ (test j lo hi) hT
  have h₁ := bd (n+1) (by omega) le_rfl
  have h₂ := bd n le_rfl (by omega)
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Scan

end FlagRecovery.Pressure
