import LWFrequencySeries
import LWOscillationProof

/-!
Passage from two estimates on realizable jets to a comparison of two members
of the weight family.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Channel

open Real

namespace Channel
variable {m : ℕ → Weight} {T : Response m} {u v w : Weight} {a b c d : ℝ}

/-- The role of the second bound is to preserve a full band of real
oscillations. -/
theorem realAxis (h : Channel T w v d c) (p : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Bounds v (T.T (waveJet p ξ)) 1 (h.B * exp (w.omegaFn (ξ/d))) c := by
  obtain ⟨hf,he⟩ := wave_core m hξ p
  rw [← he]
  apply h.bound _ hf _ (exp_pos _)
  intro j x _
  rw [(rows_smooth (wave_all p ξ)).2,wave,abs_mul,abs_of_pos (pow_pos hξ j)]
  exact (mul_le_of_le_one_right (pow_pos hξ j).le (abs_cos_le_one _)).trans
    (wave_cost w h.bpos hξ j)

/-- The same pair of estimates supplies the entire power series and its
real axis bound. Neither convergence nor an analytic continuation
hypothesis is required of the response. -/
def tests (h : Channel T v u b a) (g : Channel T w v d c)
    (hu : ∀ i, v.M i ≤ u.M i) (hv : ∀ i, w.M i ≤ v.M i)
    (hd : d ≤ c) (hs : 4096*c ≤ b/overhead) : Tests u v w where
  a := a
  r := b/overhead
  c := c
  d := d
  B := max h.B g.B
  apos := h.apos
  cpos := g.apos
  dpos := g.bpos
  dc := hd
  separation := hs
  Bpos := h.Bpos.trans_le (le_max_left _ _)
  uv := hu
  vw := hv
  col := fun n => T.T (unitJet n)
  out := fun p ξ => T.T (waveJet p ξ)
  column := by
    intro k j x hx
    have hpos := div_pos h.bpos overhead_pos
    have ha := h.apos
    have hm := u.M_pos j
    have hl := v.L_pos k
    apply (h.column k j x hx).trans
    gcongr
    exact le_max_left _ _
  realAxis := by
    intro p ξ hξ j x hx
    have hc := g.apos
    have hm := v.M_pos j
    apply (g.realAxis p hξ j x hx).trans
    gcongr
    exact le_max_right _ _
  deriv := by
    intro p ξ hξ
    obtain ⟨hf,he⟩ := wave_core m hξ p
    rw [← he]
    exact T.tower _ hf
  zero := by
    intro p ξ hξ j
    obtain ⟨hf,he⟩ := wave_core m hξ p
    have hk := T.keeps _ hf j
    rw [he] at hk
    exact hk
  series := fun p _ hξ j _ hx => h.series p hξ j hx
end Channel

end Channel

section Change

namespace Channel
variable {m : ℕ → Weight} {T : Response m} {u v w : Weight} {a b c d : ℝ}

def restrict (h : Channel T v u b a) (hm : ∀ i, w.M i ≤ v.M i)
    (hd : 0 < d) (he : d ≤ b) : Channel T w u d a where
  bpos := hd
  apos := h.apos
  R := h.R
  B := h.B
  Rpos := h.Rpos
  Bpos := h.Bpos
  bound := by
    intro f hf C hC hc
    apply h.bound f hf C hC
    intro i x hx
    have hbb := h.bpos
    have hp := w.M_pos i
    apply (hc i x hx).trans
    gcongr
    exact hm i

def relax (g : Channel T w v d c) (hm : ∀ i, v.M i ≤ u.M i)
    (ha : c ≤ a) : Channel T w u d a where
  bpos := g.bpos
  apos := g.apos.trans_le ha
  R := g.R
  B := g.B
  Rpos := g.Rpos
  Bpos := g.Bpos
  bound := by
    intro f hf C hC hc i x hx
    have hp := v.M_pos i
    have hB := g.Bpos
    have hy := g.apos
    have haa := hy.trans_le ha
    apply (g.bound f hf C hC hc i x hx).trans
    gcongr
    exact hm i

end Channel

/-- Single-matrix estimates on the smallest common test space.
The position of the universal scale quantifier distinguishes the types. -/
def Response.forward {m : ℕ → Weight} (T : Response m) :=
  ∀ i b, 0 < b → ∃ j a, Nonempty (Channel T (m i) (m j) b a)

def Response.backward {m : ℕ → Weight} (T : Response m) :=
  ∀ j a, 0 < a → ∃ i b, Nonempty (Channel T (m i) (m j) b a)

def Increasing (m : ℕ → Weight) := ∀ {i j : ℕ}, i ≤ j → ∀ k, (m i).M k ≤ (m j).M k
def Decreasing (m : ℕ → Weight) := ∀ {i j : ℕ}, i ≤ j → ∀ k, (m j).M k ≤ (m i).M k

variable {m : ℕ → Weight} {T : Response m}

theorem Response.forward.next (ht : T.forward) (hm : Increasing m)
    (i : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ j a, i ≤ j ∧ b ≤ a ∧ Nonempty (Channel T (m i) (m j) b a) := by
  obtain ⟨j,a,⟨g⟩⟩ := ht i b hb
  exact ⟨max i j,max b a,le_max_left _ _,le_max_left _ _,
    ⟨g.relax (hm (le_max_right _ _)) (le_max_right _ _)⟩⟩

theorem Response.backward.prev (ht : T.backward) (hm : Decreasing m)
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ i b, j ≤ i ∧ b ≤ a ∧ Nonempty (Channel T (m i) (m j) b a) := by
  obtain ⟨i,b,⟨h⟩⟩ := ht j a ha
  exact ⟨max i j,min b a,le_max_right _ _,min_le_right _ _,
    ⟨h.restrict (hm (le_max_left _ _)) (lt_min h.bpos ha) (min_le_left _ _)⟩⟩

end Change

section MatrixGain

/-- A comparison with the extremal point weight. -/
def Gain (w u : Weight) (K : ℝ) := 1 ≤ K ∧ ∀ n, w.M n ≤ K^n*u.L n

lemma gain_of_tests {u v w : Weight} (h : Tests u v w) : ∃ K, Gain w u K := by
  obtain ⟨L,C,hL,hC,hb⟩ := h.coefficient_control
  refine ⟨C*L,one_le_mul_of_one_le_of_one_le hC hL,?_⟩
  intro n
  rcases n.eq_zero_or_pos with hn|hn
  · subst n; simp [Weight.L,least]
  have hp := zero_lt_one.trans_le hL
  have hu := u.L_pos n
  rw [mul_pow]
  exact (hb n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hC hn.ne') (pow_pos hp _).le) hu.le)

variable {m : ℕ → Weight} {T : Response m}

theorem Response.forward.tests (ht : T.forward) (hm : Increasing m) (i : ℕ) :
    ∃ j k, i ≤ j ∧ j ≤ k ∧ Nonempty (Tests (m k) (m j) (m i)) := by
  obtain ⟨j,c,hij,hc,⟨g⟩⟩ := ht.next hm i zero_lt_one
  have hd := overhead_pos
  have hp := zero_lt_one.trans_le hc
  obtain ⟨k,a,hjk,_,⟨h⟩⟩ := ht.next hm j (by positivity : 0 < 4096*c*overhead)
  exact ⟨j,k,hij,hjk,⟨h.tests g (hm hjk) (hm hij) hc
    (by rw [mul_div_cancel_right₀ _ hd.ne'])⟩⟩

theorem Response.backward.tests (ht : T.backward) (hm : Decreasing m) (k : ℕ) :
    ∃ j i, k ≤ j ∧ j ≤ i ∧ Nonempty (Tests (m k) (m j) (m i)) := by
  obtain ⟨j,b,hkj,_,⟨h⟩⟩ := ht.prev hm k zero_lt_one
  have hp := h.bpos
  have hd := overhead_pos
  obtain ⟨i,d,hji,hd',⟨g⟩⟩ := ht.prev hm j (by positivity : 0 < b/overhead/4096)
  exact ⟨j,i,hkj,hji,⟨h.tests g (hm hkj) (hm hji) hd'
    (by rw [mul_div_cancel₀ _ (by norm_num : (4096:ℝ) ≠ 0)])⟩⟩

theorem Response.forward.gain (ht : T.forward) (hm : Increasing m) (i : ℕ) :
    ∃ k K, i ≤ k ∧ Gain (m i) (m k) K := by
  obtain ⟨_,k,hj,hk,⟨h⟩⟩ := ht.tests hm i
  obtain ⟨K,hK⟩ := gain_of_tests h
  exact ⟨k,K,hj.trans hk,hK⟩

theorem Response.backward.gain (ht : T.backward) (hm : Decreasing m) (k : ℕ) :
    ∃ i K, k ≤ i ∧ Gain (m i) (m k) K := by
  obtain ⟨_,i,hj,hi,⟨h⟩⟩ := ht.tests hm k
  obtain ⟨K,hK⟩ := gain_of_tests h
  exact ⟨i,K,hj.trans hi,hK⟩

end MatrixGain

end MixedWhitney.Linear
