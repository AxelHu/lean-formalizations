import GridPivot

/-!
Given a joint deficit, unbalanced tests move one array through
the whole allowed range. Otherwise there is a common level usable
from both sides. Prefix entropies here come from actual arrays.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset PadicOverlap

variable {s t : ℕ → ℝ} {a b c d : ℕ} {h : Grid} {qx qy : ℝ}

theorem switch_level {lo hi z : ℝ} (lh : lo ≤ hi)
    (left : score h a b qx (depth s t d lo) < z)
    (right : score (flip h) c d qy (depth t s b (-hi)) < z)
    (joint : ∀ r, lo ≤ r → r ≤ hi → z+z ≤
      score h a b qx (depth s t d r) + score (flip h) c d qy (depth t s b (-r))) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ z ≤ score h a b qx (depth s t d r) ∧
      z ≤ score (flip h) c d qy (depth t s b (-r)) := by
  let cuts := insert lo (insert hi (breaks s t b d))
  have mem : ∀ k ∈ breaks s t b d, k ∈ cuts :=
    fun _ hk => mem_insert_of_mem (mem_insert_of_mem hk)
  refine meet cuts (fun r => score h a b qx (depth s t d r))
    (fun r => score (flip h) c d qy (depth t s b (-r)))
    (by simp [cuts]) (by simp [cuts]) lh left right joint ?_
  intro p u r pu ur gap
  constructor
  · apply same_score pu.le
    intro k hk ku
    exact (gap k (mem k hk)).resolve_right (not_le.mpr (ku.trans_lt ur))
  apply same_score (neg_le_neg ur.le)
  intro k hk ku
  have move := gap (-k) (mem _ (opposite hk))
  rcases move with impossible | early
  · linarith only [ku,pu,impossible]
  linarith only [early]

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)
  (x : ℕ → Ω → X) (y : ℕ → Ω → Y)

theorem schedule (ms : Monotone s) (mt : Monotone t)
    (ab : a ≤ b) (cd : c ≤ d) {lo hi z e : ℝ} (lh : lo ≤ hi)
    (loss : ∀ r, lo ≤ r → r ≤ hi →
      lost (entropy μ key x y) (depth s t d r) a b c +
      lost (entropy μ key y x) (depth t s b (-r)) c d a ≤ e)
    (gap : entropy μ key x y b d - entropy μ key x y a c + e + z + z ≤ qx + qy) :
    let A := fun r => score (entropy μ key x y) a b qx (depth s t d r)
    let B := fun r => score (entropy μ key y x) c d qy (depth t s b (-r))
    (∀ r, lo ≤ r → z ≤ A r) ∨
      (∀ r, r ≤ hi → z ≤ B r) ∨
      ∃ pivot, lo ≤ pivot ∧ pivot ≤ hi ∧
        (∀ r, pivot ≤ r → z ≤ A r) ∧ (∀ r, r ≤ pivot → z ≤ B r) := by
  intro A B
  by_cases high : z ≤ A lo
  · exact Or.inl fun _ le => high.trans (score_mono (valid μ key x y) le)
  by_cases low : z ≤ B hi
  · exact Or.inr (Or.inl fun _ le => low.trans (score_mono (valid μ key y x) (neg_le_neg le)))
  have joint : ∀ r, lo ≤ r → r ≤ hi → z+z ≤ A r + B r := by
    intro r l r'
    have q := sum_scores μ key x y ms mt ab cd r qx qy
    dsimp only at q
    rw [flip_entropy] at q
    unfold A B
    linarith only [loss r l r',gap,q]
  unfold A at high joint
  unfold B at low joint
  rw [← flip_entropy μ key x y] at low joint
  obtain ⟨p,hp,ph,xp,yp⟩ := switch_level lh (lt_of_not_ge high) (lt_of_not_ge low) joint
  rw [flip_entropy] at yp
  exact Or.inr (Or.inr ⟨p,hp,ph,
    fun _ le => xp.trans (score_mono (valid μ key x y) le),
    fun _ le => yp.trans (score_mono (valid μ key y x) (neg_le_neg le))⟩)

end FlagRecovery.Lag
