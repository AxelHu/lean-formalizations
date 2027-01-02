import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Nested intervals and inverse Hölder coding -/


noncomputable section
open Filter Set Topology
open scoped NNReal ENNReal

namespace Simultaneous


/-- The set of parameters hit after every finite cutoff. -/
def infinitelyOften (T : ℕ → Set ℝ) : Set ℝ :=
  {x | ∀ N : ℕ, ∃ n ≥ N, x ∈ T n}

/-- A lower bound obtained from an inverse Hölder coding of a real interval. -/
theorem dimension_of_coding {s : ℝ} (hs : 0 < s) (E : Set ℝ)
    (f : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ E)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      |t - u| ≤ 8 * |f t - f u| ^ s) :
    ENNReal.ofReal s ≤ dimH E := by
  let I := Icc (0 : ℝ) 1
  have hinj : InjOn f I := by
    intro t ht u hu he
    have h := hsep t ht u hu
    rw [he, sub_self, abs_zero, Real.zero_rpow hs.ne', mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  let g := Function.invFunOn f I
  have hleft : LeftInvOn g f I := hinj.leftInvOn_invFunOn
  let d : ℝ≥0 := ⟨s, hs.le⟩
  have hd : 0 < d := hs
  have hg : HolderOnWith 8 d g (f '' I) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [hleft ht, hleft hu, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have h := ENNReal.ofReal_le_ofReal (hsep t ht u hu)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le] at h
    simpa [d] using h
  have hi : dimH I = 1 := by
    simpa [segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1), I] using
      (Real.dimH_segment (by norm_num : (0 : ℝ) ≠ 1))
  have hle := hg.dimH_image_le hd
  rw [hleft.image_image, hi] at hle
  have hmul := (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hd.ne'))
    (Or.inl ENNReal.coe_ne_top)).mp hle
  rw [one_mul] at hmul
  have sub : f '' I ⊆ E := image_subset_iff.mpr hf
  change ENNReal.ofReal (d : ℝ) ≤ dimH E
  simpa only [ENNReal.ofReal_coe_nnreal] using hmul.trans (dimH_mono sub)

/-- A coding interval and the closed interval in which its points will land. -/
structure Tile where
  a : ℝ
  w : ℝ
  b : ℝ
  r : ℝ
  hw : 0 < w
  hr : 0 < r

namespace Tile

def src (P : Tile) := Icc P.a (P.a + P.w)
def dst (P : Tile) := Icc P.b (P.b + P.r)

def good (P : Tile) (s : ℝ) := P.w ≤ P.r ^ s

def splits (P : Tile) (s : ℝ) (N : ℝ → Tile) : Prop :=
  (∀ t ∈ P.src, t ∈ (N t).src ∧ (N t).dst ⊆ P.dst ∧
    (N t).w ≤ P.w / 2 ∧ (N t).good s) ∧
  (∀ t ∈ P.src, ∀ u ∈ P.src, N t = N u ∨
    ∀ x ∈ (N t).dst, ∀ y ∈ (N u).dst, |t-u| ≤ 8 * |x-y| ^ s)

theorem compose {P : Tile} {s : ℝ} {N : ℝ → Tile} {M : Tile → ℝ → Tile}
    (hN : P.splits s N)
    (hM : ∀ t ∈ P.src, (N t).splits s (M (N t))) :
    P.splits s (fun t => M (N t) t) := by
  constructor
  · intro t ht
    obtain ⟨h, hsub, hw, _⟩ := hN.1 t ht
    obtain ⟨h', hsub', hw', hg⟩ := (hM t ht).1 t h
    exact ⟨h', hsub'.trans hsub, by linarith [P.hw], hg⟩
  · intro t ht u hu
    obtain ⟨h, -⟩ := hN.1 t ht
    obtain ⟨h', -⟩ := hN.1 u hu
    rcases hN.2 t ht u hu with he | he
    · change M (N t) t = M (N u) u ∨
        ∀ x ∈ (M (N t) t).dst, ∀ y ∈ (M (N u) u).dst, |t-u| ≤ 8 * |x-y| ^ s
      rw [← he] at h' ⊢
      exact (hM t ht).2 t h u h'
    · right
      intro x hx y hy
      exact he x (((hM t ht).1 t h).2.1 hx) y (((hM u hu).1 u h').2.1 hy)

end Tile

def refinable (T : ℕ → Set ℝ) (s : ℝ) :=
  ∀ (P : Tile), P.good s → ∀ j : ℕ,
    ∃ N : ℝ → Tile, P.splits s N ∧
      ∀ t ∈ P.src, ∃ n ≥ j, (N t).dst ⊆ T n

namespace Tile

def root : Tile := ⟨0, 1, 0, 1, by norm_num, by norm_num⟩

def path (next : ℕ → Tile → ℝ → Tile) (t : ℝ) : ℕ → Tile
  | 0 => root
  | n+1 => next n (path next t n) t

structure Rule (T : ℕ → Set ℝ) (s : ℝ) where
  next : ℕ → Tile → ℝ → Tile
  split : ∀ (n : ℕ) (P : Tile), P.good s → P.splits s (next n P)
  marked : ∀ (n : ℕ) (P : Tile), P.good s → ∀ t ∈ P.src, ∃ i ≥ n, (next n P t).dst ⊆ T i

namespace Rule

variable {T : ℕ → Set ℝ} {s : ℝ} (F : Rule T s)

theorem path_props {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    t ∈ (path F.next t n).src ∧ (path F.next t n).good s ∧
      (path F.next t n).w ≤ (1/2 : ℝ)^n := by
  induction n with
  | zero =>
    simpa [path, root, src, good] using ht
  | succ n ih =>
    obtain ⟨h, -, hw, hg⟩ := (F.split n _ ih.2.1).1 t ih.1
    refine ⟨h, hg, ?_⟩
    rw [path, pow_succ]
    linarith [ih.2.2]

theorem path_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (path F.next t (n+1)).dst ⊆ (path F.next t n).dst := by
  obtain ⟨h, hg, -⟩ := F.path_props ht n
  exact ((F.split n _ hg).1 t h).2.1

theorem path_has_point {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x, ∀ n, x ∈ (path F.next t n).dst := by
  have ne (n : ℕ) : (path F.next t n).dst.Nonempty :=
    ⟨_, le_rfl, le_add_of_nonneg_right (path F.next t n).hr.le⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (path F.next t n).dst) (F.path_sub ht) ne isCompact_Icc
    (fun _ => isClosed_Icc)
  exact ⟨x, mem_iInter.mp hx⟩

theorem hits {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : ∀ n, x ∈ (path F.next t n).dst) :
    x ∈ Icc (0 : ℝ) 1 ∩ infinitelyOften T := by
  refine ⟨by simpa [path, root, dst] using hx 0, ?_⟩
  intro n
  obtain ⟨hm, hg, -⟩ := F.path_props ht n
  obtain ⟨i, hi, hsub⟩ := F.marked n _ hg t hm
  exact ⟨i, hi, hsub (hx (n+1))⟩

theorem separation {t u x y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : ∀ n, x ∈ (path F.next t n).dst)
    (hy : ∀ n, y ∈ (path F.next u n).dst) :
    |t-u| ≤ 8 * |x-y| ^ s := by
  by_contra! hbad
  have he (n : ℕ) : path F.next t n = path F.next u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨h, hg, -⟩ := F.path_props ht n
      have h' := (F.path_props hu n).1
      rw [← ih] at h'
      have hx' := hx (n+1)
      have hy' := hy (n+1)
      rw [path] at hx'
      rw [path, ← ih] at hy'
      rw [path, path, ← ih]
      exact ((F.split n _ hg).2 t h u h').resolve_right
        (fun k => hbad.not_ge (k x hx' y hy'))
  have hp : 0 < |t-u| := lt_of_le_of_lt (by positivity) hbad
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨h, -, hw⟩ := F.path_props ht n
  have h' := (F.path_props hu n).1
  rw [← he n] at h'
  change _ ≤ t ∧ t ≤ _ at h
  change _ ≤ u ∧ u ≤ _ at h'
  rw [lt_abs] at hn
  rcases hn with hn | hn <;> linarith

end Rule
end Tile

theorem dimension_of_refinable {s : ℝ} (hs : 0 < s)
    {T : ℕ → Set ℝ} (h : refinable T s) :
    ENNReal.ofReal s ≤ dimH (Icc (0 : ℝ) 1 ∩ infinitelyOften T) := by
  classical
  have hstep (n : ℕ) (P : Tile) : ∃ N, P.good s →
      P.splits s N ∧ ∀ t ∈ P.src, ∃ i ≥ n, (N t).dst ⊆ T i := by
    by_cases hp : P.good s
    · obtain ⟨N, hN⟩ := h P hp n
      exact ⟨N, fun _ => hN⟩
    · exact ⟨fun _ => P, fun hg => (hp hg).elim⟩
  choose next hnext using hstep
  let F : Tile.Rule T s := ⟨next, fun n P hp => (hnext n P hp).1,
    fun n P hp => (hnext n P hp).2⟩
  have hpoint (t : ℝ) : ∃ x, t ∈ Icc (0 : ℝ) 1 →
      ∀ n, x ∈ (Tile.path F.next t n).dst := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx⟩ := F.path_has_point ht
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (ht h').elim⟩
  choose f hf using hpoint
  exact dimension_of_coding hs _ f (fun t ht => F.hits ht (hf t ht))
    (fun t ht u hu => F.separation ht hu (hf t ht) (hf u hu))

end Simultaneous
