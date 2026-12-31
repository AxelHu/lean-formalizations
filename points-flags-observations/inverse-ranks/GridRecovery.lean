import SingleCut
import GapProfile

/-! ### GridCash -/

noncomputable section

open scoped Classical

namespace PriceGrid

open SharpProbe
open GapProfile

/-! Integer readings from individually rounded peak heights. The intervals
are one-sided because charges are perturbed in only one direction. -/

open Finset
variable {V : Type} [DecidableEq V] {r : Table V}
variable {E P : Finset V} {q : V → ℝ} {δ v ε : ℝ}

structure NearGrid (q : V → ℝ) (E : Finset V) (δ v : ℝ) : Prop where
  inside : ∀ a ∈ E, ∃ n : ℤ, 1 ≤ n ∧ δ * n - v ≤ 1 - q a ∧ 1 - q a ≤ δ * n
  outside : ∀ a ∉ E, 1 ≤ q a

theorem NearGrid.sum_bounds (hq : NearGrid q E δ v) (hp : P ⊆ E) :
    ∃ N : ℤ, δ * N - P.card * v ≤ gain q 1 P ∧ gain q 1 P ≤ δ * N := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp [gain]⟩
  | @insert a P ha ih =>
    obtain ⟨N, hl, hu⟩ := ih ((subset_insert _ _).trans hp)
    obtain ⟨n, _, h₁, h₂⟩ := hq.inside a (hp (mem_insert_self _ _))
    refine ⟨n + N, ?_⟩
    unfold gain at *
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, Int.cast_add]
    constructor <;> linarith

/-- One consistent pair of integers on the two caps. -/
def Pair (δ ε w x y : ℝ) (m : ℕ) : Prop :=
  ∃ N : ℤ, δ * N - w - ε ≤ x ∧ x ≤ δ * N + ε ∧
    δ * (N - (m : ℤ) : ℤ) - ε ≤ y ∧ y ≤ δ * (N - (m : ℤ) : ℤ) + w + ε

theorem Pair.unique {w x y : ℝ} {m n : ℕ} (hp : 0 < δ) (hw : w + 2 * ε < δ)
    (hm : Pair δ ε w x y m) (hn : Pair δ ε w x y n) : m = n := by
  have step {a b : ℤ} (h : δ * a ≤ δ * b + w + 2 * ε) : a ≤ b := by
    by_contra! h'
    have hi : (b : ℝ) + 1 ≤ a := by exact_mod_cast h'
    linarith [mul_le_mul_of_nonneg_left hi hp.le]
  obtain ⟨M, h₁, h₂, h₃, h₄⟩ := hm
  obtain ⟨N, h₅, h₆, h₇, h₈⟩ := hn
  have hu : M = N := le_antisymm (step (by linarith)) (step (by linarith))
  have hl : M - (m : ℤ) = N - (n : ℤ) :=
    le_antisymm (step (by linarith)) (step (by linarith))
  omega

variable [Fintype V] {c : Costs V} {A B : ℝ} {data : Allowance → ℝ}

theorem pair_of_accurate (hr : RankLaw r) (ha : 0 ≤ A) (hb : A ≤ B)
    (hp : 0 < δ) (hu : δ ≤ 1) (hv : 0 ≤ v) (hs : v ≤ δ) (he : 0 ≤ ε)
    (hq : NearGrid (c.quote A B) E δ v) (hd : Accurate c E r data ε) :
    Pair δ ε (E.card * v) (peak c E A B 1 data) (peak c E A B (1 - δ + v) data) (r E) := by
  have hi : ∀ a ∈ E, c.quote A B a ≤ 1 - δ + v := by
    intro a h
    obtain ⟨n, hn, hl, _⟩ := hq.inside a h
    have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  obtain ⟨P, hP⟩ := ranked_prefix (c.quote A B) hr E
  have hl : 0 ≤ 1 - δ + v := by linarith
  have ht : 1 - δ + v ≤ 1 := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (peak_bound hr ha hb (show (0:ℝ) ≤ 1 by norm_num)
    (fun a h => (hi a h).trans ht) hq.outside hP hd)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (peak_bound hr ha hb hl hi
    (fun a h => ht.trans (hq.outside a h)) hP hd)
  obtain ⟨N, h₅, h₆⟩ := hq.sum_bounds hP.sub
  have h₇ := gain_change (c.quote A B) 1 (1 - δ + v) P
  have h₈ := mul_le_mul_of_nonneg_right
    (show (P.card:ℝ) ≤ E.card by exact_mod_cast card_le_card hP.sub) hv
  have h₉ := mul_le_mul_of_nonneg_right ht he
  rw [hP.full]
  refine ⟨N, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

end PriceGrid
end

/-! ### GridFree -/

noncomputable section

open scoped Classical

namespace PriceGrid

open SharpProbe
open GapProfile

/-! A chosen spectrum. No data outside the subset budgets, and no
information on any other rank, is supplied to the observer. -/

open scoped Matrix.Norms.Operator
open Finset

variable {d : ℕ} {s : Spectrum d} {E : Finset (Col d)} {A B δ ε v : ℝ}

def SingleExperiment (s : Spectrum d) (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    (∀ Y ∈ cell d, AnalyticAt ℝ F Y) → (∀ Y ∈ cell d, AnalyticAt ℝ G Y) →
    ∀ data : Allowance → ℝ,
    (∀ S ⊆ E, |data (s.cost.total S) - observed s F (s.cost.total S)| ≤ ε) →
    (∀ S ⊆ E, |data (s.cost.total S) - observed s G (s.cost.total S)| ≤ ε) →
    genericRank F E = genericRank G E

theorem SingleExperiment.identifiable (h : SingleExperiment s E ε) : Identifiable E ε := by
  intro k l F G hF hG data
  choose f hf using data s
  exact h F G hF hG f (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)

theorem read_grid (ha : 0 ≤ A) (hb : A ≤ B) (hp : 0 < δ) (hu : δ ≤ 1)
    (hv : 0 ≤ v) (hs : v ≤ δ) (he : 0 ≤ ε)
    (hq : NearGrid (s.cost.quote A B) E δ v) (hw : E.card * v + 2 * ε < δ) :
    SingleExperiment s E ε := by
  intro k l F G hF hG data hd hdata
  obtain ⟨hr, h⟩ := generic_law hF
  obtain ⟨hr', h'⟩ := generic_law hG
  apply Pair.unique hp hw (x := peak s.cost E A B 1 data)
    (y := peak s.cost E A B (1 - δ + v) data)
  · apply pair_of_accurate hr ha hb hp hu hv hs he hq
    unfold Accurate
    rw [h]
    exact hd
  apply pair_of_accurate hr' ha hb hp hu hv hs he hq
  unfold Accurate
  rw [h']
  exact hdata

theorem allowance (n : ℕ) (he : 0 ≤ ε) (ht : 2 * ε < δ) :
    ∃ v : ℝ, 0 < v ∧ v ≤ δ ∧ n * v + 2 * ε < δ := by
  let v := (δ - 2 * ε) / (n + 1 : ℝ)
  have hv : 0 < v := div_pos (sub_pos.mpr ht) (by positivity)
  have hh : ((n:ℝ) + 1) * v = δ - 2 * ε := by
    exact mul_div_cancel₀ _ (by positivity)
  have hn : 0 ≤ (n:ℝ) * v := by positivity
  exact ⟨v, hv, by linarith, by linarith⟩

end PriceGrid
end

/-! ### GridPotential -/

noncomputable section

open scoped Classical

namespace PriceGrid

open SharpProbe
open GapProfile

/-! Uncrossed cuts: the optimal closed margin is reciprocal and one can
choose the ordered potentials on that grid. -/

variable {d i : ℕ} {J : Family} {δ : ℝ}

def Uncrossed (d i : ℕ) (J : Family) : Prop :=
  ∀ a b : Fin d, a.val < i → i ≤ b.val → ¬ J a.val b.val

theorem integer_margin (hd : 2 ≤ d) (hJ : Ideal d J) (hu : Uncrossed d i J) :
    Reciprocal d (bestGap d i J) := by
  by_contra hn
  have h : bestGap d i J < 1 := (best_bounds hd hJ i).2.lt_of_ne fun h =>
    hn ⟨1, by omega, by simp [h]⟩
  obtain ⟨_, a, b, hab, _⟩ := active_boundary hd hJ rfl h hn
  have h₁ := hab.1.before
  have h₂ := hab.1.after
  exact hu a b (by omega) (by omega) hab.2

theorem tax_units {k : ℤ} (hk : δ * k = 1) (J : Family) (a b : Fin d) :
    ∃ n : ℤ, tax J δ a b = δ * n := by
  unfold tax
  split_ifs
  · exact ⟨k - 1, by push_cast; linarith⟩
  · refine ⟨k * (d + 1 : ℤ), ?_⟩
    push_cast
    rw [← mul_assoc, hk, one_mul]
  · exact ⟨-k, by push_cast; linarith⟩
  exact ⟨0, by simp⟩

theorem path_units {k : ℤ} (hk : δ * k = 1) (J : Family) (l : List (Fin d)) (b : Fin d) :
    ∃ n : ℤ, run (tax J δ) l b = δ * n := by
  induction l with
  | nil => exact ⟨0, by simp [run]⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := tax_units hk J a (l.headD b)
    obtain ⟨n, hn⟩ := ih
    exact ⟨m+n, by rw [run, hm, hn, Int.cast_add, mul_add]⟩

theorem grid_potential (hd : 2 ≤ d) (hJ : Ideal d J) (hu : Uncrossed d i J)
    (he : δ = bestGap d i J) :
    (∃ k : ℤ, δ * k = 1) ∧ ∃ p : Fin d → ℝ, Monotone p ∧ (∀ a, 0 ≤ p a) ∧
       FlagCut J p δ ∧ ∀ a, ∃ n : ℤ, p a = δ * n := by
  obtain ⟨k, _, hk⟩ := integer_margin hd hJ hu
  rw [← he] at hk
  have hk' : δ * (k : ℤ) = 1 := by simpa using hk
  let o : Fin d := ⟨0, by omega⟩
  have hs : Tests d i J δ := he.symm ▸ optimal_tests hd hJ i
  obtain ⟨p, ho, hf, ht⟩ := potential hs.cycles o
  obtain ⟨hm, hc⟩ := ordered_potential hf
  refine ⟨⟨k, hk'⟩, p, hm, fun a => ho ▸ hm (show o ≤ a from Nat.zero_le _), hc, ?_⟩
  intro a
  obtain ⟨l, _, _, ha⟩ := ht a
  rw [ha]
  exact path_units hk' J l a

end PriceGrid
end

/-! ### GridShift -/

noncomputable section

open scoped Classical

namespace PriceGrid

open SharpProbe
open GapProfile

/-! Use a large step outside the point prefix. All selected point
charges are small, and selected intervals do not see the step. -/

variable {d i : ℕ} {J : Family} {p : Fin d → ℝ} {δ v A L η : ℝ}

theorem small_price (hd : 2 ≤ d) (hp : ∀ a, 0 < p a) (hm : StrictMono p)
    (hv : 0 < v) (hs : v ≤ 1) : ∃ A L : ℝ, 0 < A ∧ A ≤ 1 ∧ 0 < L ∧ A * L = 1 ∧
    ∀ a, A * p a ≤ v := by
  let b : Fin d := ⟨d - 1, by omega⟩
  let A := v / (p b + 1)
  have hb := hp b
  have ha : 0 < A := by unfold A; positivity
  have h₁ : A * (p b + 1) = v := div_mul_cancel₀ _ (by positivity)
  have h₂ : A ≤ 1 := (div_le_iff₀ (by positivity : 0 < p b + 1)).mpr (by linarith)
  refine ⟨A, A⁻¹, ha, h₂, inv_pos.mpr ha, mul_inv_cancel₀ ha.ne', fun a => ?_⟩
  have hab : a ≤ b := Fin.le_def.mpr (by dsimp [b]; omega)
  linarith [mul_le_mul_of_nonneg_left (hm.monotone hab) ha.le]

theorem shift_order (i : ℕ) (hL : 0 < L) {a b : Fin d} (h : a < b) :
    p b - p a ≤ part p i L b - part p i L a := by
  have h' : a.val < b.val := h
  unfold part
  split_ifs <;> linarith

theorem shift_equal (h : Uncrossed d i J) (L : ℝ) {a b : Fin d} (hab : a < b)
    (hj : J a.val b.val) : part p i L b - part p i L a = p b - p a := by
  have h' : a.val < b.val := hab
  obtain hl | hl := lt_or_ge b.val i
  · simp [part, hl, h'.trans hl]
  have hu : ¬ a.val < i := fun e => h a b e hl hj
  simp [part, hu, not_lt.mpr hl]

theorem raise_order (he : 0 < η) {a b : Fin d} (h : a < b) :
    p b - p a ≤ raiseBy p η b - raiseBy p η a := by
  have hi : (a.val : ℝ) < b.val := by exact_mod_cast (show a.val < b.val from h)
  unfold raiseBy
  nlinarith

theorem tilt_step (i : ℕ) (hm : Monotone p) (hn : ∀ a, 0 ≤ p a)
    (he : 0 < η) (hL : 0 < L) : ∃ s : Spectrum d, s.exponent = part (raiseBy p η) i L := by
  obtain ⟨hp, hc⟩ := growth hm hn he
  refine ⟨⟨part (raiseBy p η) i L, ?_, ?_⟩, rfl⟩
  · intro a
    unfold part
    split_ifs <;> linarith [hp a]
  intro a b h
  linarith [hc h, shift_order (p := raiseBy p η) i hL h]

theorem positive_unit {n : ℤ} (hp : 0 < δ) (hn : δ ≤ δ * n) : 1 ≤ n := by
  have : (1 : ℝ) ≤ n := le_of_mul_le_mul_left (by linarith : δ * 1 ≤ δ * n) hp
  exact_mod_cast this

end PriceGrid
end

/-! ### GridRecover -/

noncomputable section

open scoped Classical

namespace PriceGrid

open SharpProbe
open GapProfile

/-! Without a crossing, one chosen strict spectrum realizes the full
threshold with no earlier rank information. -/

variable {d i : ℕ} {J : Family} {δ ε v : ℝ}

theorem realization (hd : 2 ≤ d) (hJ : Ideal d J) (hu : Uncrossed d i J)
    (he : δ = bestGap d i J) (hv : 0 < v) (hs : v ≤ 1) :
    ∃ (s : Spectrum d) (A : ℝ), 0 ≤ A ∧ A ≤ 1 ∧
      NearGrid (s.cost.quote A 1) (columns d i J) δ v := by
  have hp : 0 < δ := he.symm ▸ (available hd).pos.trans_le (best_bounds hd hJ i).1
  have hh : δ ≤ 1 := he.symm ▸ (best_bounds hd hJ i).2
  obtain ⟨⟨k, hk⟩, p, hm, hn, hc, hgrid⟩ := grid_potential hd hJ hu he
  obtain ⟨η, hη, hsmall⟩ := pick_step hd hv
  rw [sub_zero] at hsmall
  obtain ⟨hpos, hinc⟩ := growth hm hn hη
  obtain ⟨A, L, ha, hb, hL, hA, hlow⟩ := small_price hd hpos hinc hv hs
  obtain ⟨s, h⟩ := tilt_step i hm hn hη hL
  refine ⟨s, A, ha.le, hb, ?_, ?_⟩
  · rintro (a | x) hx
    · have hl := point_mem.mp hx
      rw [Spectrum.cost, price_point, h, part, if_pos hl, add_zero]
      exact ⟨k, positive_unit hp (hh.trans_eq hk.symm), by linarith [hlow a],
        by linarith [mul_nonneg ha.le (hpos a).le]⟩
    have hj := flag_mem.mp hx
    have ht := ordered x
    rw [Spectrum.cost, price_flag, one_mul, one_mul, h, shift_equal hu L ht hj]
    obtain ⟨m, hm⟩ := hgrid (lo x)
    obtain ⟨n, hn⟩ := hgrid (hi x)
    have eq : δ * ((k - n + m : ℤ) : ℝ) = 1 - (p (hi x) - p (lo x)) := by
      push_cast
      linarith
    refine ⟨k - n + m, positive_unit hp (by linarith [(hc ht).1 hj]), ?_, ?_⟩
    · linarith [(change p (hi x) hη).2, (change p (lo x) hη).1]
    linarith [raise_order (p := p) hη ht]
  rintro (a | x) hx
  · have hl := mt point_mem.mpr hx
    rw [Spectrum.cost, price_point, h, part, if_neg hl, mul_add, hA]
    linarith [mul_nonneg ha.le (hpos a).le]
  have hj := mt flag_mem.mpr hx
  have ht := ordered x
  rw [Spectrum.cost, price_flag, one_mul, one_mul, h]
  exact ((hc ht).2 hj).trans ((raise_order hη ht).trans (shift_order i hL ht))

theorem single_of_noise (hd : 2 ≤ d) (hJ : Ideal d J) (hu : Uncrossed d i J)
    (he : 0 ≤ ε) (ht : 2 * ε < bestGap d i J) :
    ∃ s : Spectrum d, SingleExperiment s (columns d i J) ε := by
  have hp := (available hd).pos.trans_le (best_bounds hd hJ i).1
  have hh := (best_bounds hd hJ i).2
  obtain ⟨v, hv, hs, hw⟩ := allowance (columns d i J).card he ht
  obtain ⟨s, _, ha, hb, hq⟩ := realization hd hJ hu rfl hv (hs.trans hh)
  exact ⟨s, read_grid ha hb hp hh hv.le hs he hq hw⟩

theorem no_prior (hd : 2 ≤ d) (hJ : Ideal d J) (hu : Uncrossed d i J)
    (hn : (columns d i J).Nonempty) (he : 0 ≤ ε) :
    ((∃ s, SingleExperiment s (columns d i J) ε) ↔ 2 * ε < bestGap d i J) ∧
    (Identifiable (columns d i J) ε ↔ 2 * ε < bestGap d i J) := by
  have upper : Identifiable (columns d i J) ε → 2 * ε < bestGap d i J :=
    fun h => (sharp_noise hd hJ hn he).mp (fun F G hF hG _ => h F G hF hG)
  have suff := single_of_noise hd hJ hu he
  exact ⟨⟨fun ⟨_, h⟩ => upper h.identifiable, suff⟩,
    ⟨upper, fun h => (suff h).elim fun _ z => z.identifiable⟩⟩

end PriceGrid
end
