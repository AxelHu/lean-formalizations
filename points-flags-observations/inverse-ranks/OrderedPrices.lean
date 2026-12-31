import WalkPotentials
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Sqrt

/-! ### SharpIdeal -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Strict realization of any ideal of intervals by a scalar spectrum.
Coordinates start at zero. Only pairs a < b < d matter. -/

abbrev Family := ℕ → ℕ → Prop

def Ideal (d : ℕ) (J : Family) : Prop :=
  ∀ ⦃a b k h⦄, a ≤ k → k < h → h ≤ b → b < d → J a b → J k h

structure Model (n : ℕ) (J : Family) (z : ℕ → ℝ) : Prop where
  bounds : ∀ a, a < n → 0 ≤ z a ∧ z a ≤ a
  inc : ∀ ⦃a b⦄, a < b → b < n → z a < z b
  test : ∀ ⦃a b⦄, a < b → b < n → (J a b ↔ z b - z a < 1)

variable {d n : ℕ} {J : Family} {z : ℕ → ℝ}

theorem Model.weak (hz : Model n J z) {a b : ℕ} (h : a ≤ b) (hb : b < n) :
    z a ≤ z b := by
  rcases h.eq_or_lt with rfl | ht
  · exact le_rfl
  · exact (hz.inc ht hb).le

theorem Model.extend (hz : Model n J z) (hJ : Ideal d J) (hn : n < d) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ n) ∧
      ∀ a, a < n → z a < t ∧ (J a n ↔ t - z a < 1) := by
  by_cases he : ∃ k, k < n ∧ J k n
  · let k := Nat.find he
    have hk : k < n ∧ J k n := Nat.find_spec he
    have hl : z (n - 1) < z k + 1 := by
      rcases lt_or_eq_of_le (show k ≤ n - 1 by omega) with h | h
      · have hsub := hJ le_rfl h (Nat.sub_le n 1) hn hk.2
        have hx := (hz.test h (by omega)).mp hsub
        linarith
      · rw [h]
        linarith
    let L := if k = 0 then 0 else z (k - 1) + 1
    have hL : L < z k + 1 := by
      dsimp [L]
      split
      · linarith [(hz.bounds k hk.1).1]
      · linarith [hz.inc (show k - 1 < k by omega) hk.1]
    let s := max L (z (n - 1))
    have hs : s < z k + 1 := max_lt hL hl
    obtain ⟨t, ht, hu⟩ := exists_between hs
    have hp := (le_max_right L (z (n - 1))).trans_lt ht
    have hb : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n from hk.1)
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · exact (hz.bounds (n - 1) (by omega)).1.trans hp.le
    · linarith [(hz.bounds k hk.1).2]
    intro a ha
    refine ⟨(hz.weak (show a ≤ n - 1 by omega) (by omega)).trans_lt hp, ?_⟩
    constructor
    · intro hj
      have hka : k ≤ a := Nat.find_min' he ⟨ha, hj⟩
      linarith [hz.weak hka ha]
    · intro hm
      by_cases hh : k ≤ a
      · exact hJ hh ha le_rfl hn hk.2
      have hh' : k ≠ 0 := by omega
      have hp' := (le_max_left L (z (n - 1))).trans_lt ht
      simp only [L, if_neg hh'] at hp'
      linarith [hz.weak (show a ≤ k - 1 by omega) (by omega)]
  · refine ⟨n, ⟨by positivity, le_rfl⟩, ?_⟩
    intro a ha
    have hb : (a : ℝ) + 1 ≤ n := by exact_mod_cast (show a + 1 ≤ n from ha)
    have hu := (hz.bounds a ha).2
    exact ⟨by linarith, fun h => (he ⟨a, ha, h⟩).elim, fun _ => by linarith⟩

theorem model_prefix (hJ : Ideal d J) (hn : n ≤ d) : ∃ z, Model n J z := by
  induction n with
  | zero => exact ⟨fun _ => 0, ⟨by simp, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih (by omega)
    obtain ⟨t, ht, hr⟩ := hz.extend hJ hn
    refine ⟨fun i => if i = n then t else z i, ?_, ?_, ?_⟩
    · intro a ha
      by_cases he : a = n
      · subst a; simpa using ht
      · simpa [he] using hz.bounds a (by omega)
    · intro a b hab hb
      have ha : a ≠ n := by omega
      by_cases he : b = n
      · subst b; simpa [ha] using (hr a hab).1
      · simpa [ha, he] using hz.inc hab (by omega)
    · intro a b hab hb
      have ha : a ≠ n := by omega
      by_cases he : b = n
      · subst b; simpa [ha] using (hr a hab).2
      · simpa [ha, he] using hz.test hab (by omega)

end SharpProbe
end

/-! ### SharpChart -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! From the strict model to inequalities on every directed edge. -/

variable {d : ℕ} {J : Family} {z p : Fin d → ℝ} {δ : ℝ}

structure Chart (J : Family) (z : Fin d → ℝ) : Prop where
  bounds : ∀ i, 0 ≤ z i ∧ z i ≤ i.val
  inc : StrictMono z
  test : ∀ ⦃a b⦄, a < b → (J a.val b.val ↔ z b - z a < 1)

theorem chart (hJ : Ideal d J) : ∃ z : Fin d → ℝ, Chart J z := by
  obtain ⟨z, hz⟩ := model_prefix hJ le_rfl
  exact ⟨fun i => z i.val, fun i => hz.bounds _ i.isLt,
    fun _ b h => hz.inc h b.isLt, fun _ b h => hz.test h b.isLt⟩

def FlagCut (J : Family) (p : Fin d → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃a b : Fin d⦄, a < b →
    (J a.val b.val → p b - p a ≤ 1 - δ) ∧ (¬J a.val b.val → 1 ≤ p b - p a)

theorem FlagCut.shift (h : FlagCut J p δ) (t : ℝ) :
    FlagCut J (fun i => p i + t) δ := by
  intro a b hab
  rw [add_sub_add_right_eq_sub]
  exact h hab

theorem Feasible.flag (hp : Feasible (fee z δ) p) (hz : Chart J z) (hδ : 0 ≤ δ) :
    FlagCut J p δ := by
  intro a b hab
  constructor
  · intro h
    obtain ⟨ht, hm⟩ := short_up z (sub_pos.mpr (hz.inc hab)) ((hz.test hab).mp h)
    have hx := hp a b
    rw [fee, ht, hm, Int.cast_one, Nat.cast_one] at hx
    linarith
  · intro h
    have he : 1 ≤ z b - z a := le_of_not_gt (mt (hz.test hab).mpr h)
    have hc : ⌈z a - z b⌉ ≤ (-1 : ℤ) := Int.ceil_le.mpr (by norm_num; linarith)
    have ht : toll z b a = -1 := max_eq_left hc
    have hx := hp b a
    rw [fee, ht, Int.cast_neg, Int.cast_one] at hx
    linarith [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) (mark z b a))]

theorem Feasible.mono (hp : Feasible (fee z δ) p) (hz : Chart J z) (hδ : 0 ≤ δ) :
    Monotone p := by
  intro a b hab
  have ht : toll z b a ≤ 0 := by
    unfold toll
    refine max_le (by decide) (Int.ceil_le.mpr ?_)
    rw [Int.cast_zero]
    exact sub_nonpos.mpr (hz.inc.monotone hab)
  have ht' : (toll z b a : ℝ) ≤ 0 := by exact_mod_cast ht
  have hx := hp b a
  rw [fee] at hx
  linarith [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) (mark z b a))]

theorem Feasible.from_vertex (hp : Feasible (fee z δ) p) (hz : Chart J z) (hδ : 0 ≤ δ)
    (o w : Fin d) : p w ≤ p o + w.val := by
  have ht : toll z o w ≤ (w.val : ℤ) := by
    unfold toll
    refine max_le (by omega) (Int.ceil_le.mpr ?_)
    rw [Int.cast_natCast]
    linarith [(hz.bounds w).2, (hz.bounds o).1]
  have ht' : (toll z o w : ℝ) ≤ w.val := by exact_mod_cast ht
  have hx := hp o w
  rw [fee] at hx
  linarith [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) (mark z o w))]

end SharpProbe
end

/-! ### SharpPrices -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Ordered point and flag prices, with flag price normalized to one. -/

variable {d i : ℕ} {J : Family} {δ : ℝ} {p : Fin d → ℝ} {A : ℝ}

def PointCut (i : ℕ) (p : Fin d → ℝ) (A δ : ℝ) : Prop :=
  ∀ a : Fin d, (a.val < i → A * p a ≤ 1 - δ) ∧ (i ≤ a.val → 1 ≤ A * p a)

structure Layout (i : ℕ) (J : Family) (p : Fin d → ℝ) (A δ : ℝ) : Prop where
  order : Monotone p
  nn : ∀ a, 0 ≤ p a
  price : 0 ≤ A ∧ A ≤ 1
  point : PointCut i p A δ
  flag : FlagCut J p δ

theorem price_step {U R : ℝ}
    (hu : δ ≤ U) (hr : δ * R ≤ (1 - δ) * U) :
    ∃ A t : ℝ, R ≤ t ∧ (0 ≤ A ∧ A ≤ 1) ∧ A * t ≤ 1 - δ ∧ A * (U + t) = 1 := by
  let t := max R (1 - U)
  have ht : 1 ≤ U + t := by linarith [le_max_right R (1 - U)]
  have hp : 0 < U + t := by linarith
  have hb : δ * t ≤ (1 - δ) * U := by
    unfold t
    rcases le_total R (1 - U) with hle | hle
    · rw [max_eq_right hle]
      linarith
    · rw [max_eq_left hle]
      exact hr
  refine ⟨(U + t)⁻¹, t, le_max_left _ _,
    ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ ht⟩, ?_, inv_mul_cancel₀ hp.ne'⟩
  rw [mul_comm, mul_inv_le_iff₀ hp]
  linarith

theorem endpoint (h : Margin d δ) (hJ : Ideal d J) (hi : i = 0 ∨ d ≤ i) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  obtain ⟨z, hz⟩ := chart hJ
  let o : Fin d := ⟨0, by have := h.dim; omega⟩
  obtain ⟨p, ho, hp, _⟩ := solved z h.dim h.pos.le h.cycle o
  have hm := hp.mono hz h.pos.le
  have hnn (a : Fin d) : 0 ≤ p a := ho ▸ hm (show o ≤ a from Nat.zero_le a.val)
  have hi' : 0 ≤ 1 - δ := by linarith [h.half]
  let A : ℝ := if i = 0 then 1 else 0
  have ha : 0 ≤ A ∧ A ≤ 1 := by unfold A; split <;> norm_num
  refine ⟨fun a => p a + 1, A, fun _ _ hab => by linarith [hm hab],
    fun a => by linarith [hnn a], ha, ?_, (hp.flag hz h.pos.le).shift 1⟩
  intro a
  rcases hi with rfl | hi
  · simp [A, hnn]
  · have hh : i ≠ 0 := by have := h.dim; omega
    have hs : a.val < i := by omega
    simp [A, hh, hi', hs, not_le.mpr hs]

theorem lay_out (h : Margin d δ) (hJ : Ideal d J) (i : ℕ) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  by_cases hend : i = 0 ∨ d ≤ i
  · exact endpoint h hJ hend
  obtain ⟨z, hz⟩ := chart hJ
  let o : Fin d := ⟨0, by omega⟩
  let x : Fin d := ⟨i - 1, by omega⟩
  let y : Fin d := ⟨i, by omega⟩
  have hxy : x < y := by change i - 1 < i; omega
  obtain ⟨p, hx, hp, hpath⟩ := solved z h.dim h.pos.le h.cycle x
  obtain ⟨hu, hr⟩ := joint_bound h hxy hz.inc hp hx (hpath y)
    (hp.from_vertex hz h.pos.le o)
  obtain ⟨A, t, ht, ha, hlow, hhigh⟩ := price_step hu hr
  have hm := hp.mono hz h.pos.le
  refine ⟨fun a => p a + t, A, fun _ _ hab => by linarith [hm hab],
    ?_, ha, ?_, (hp.flag hz h.pos.le).shift t⟩
  · intro a
    have ho : o ≤ a := Nat.zero_le a.val
    linarith [hm ho]
  intro a
  constructor
  · intro hal
    have haw : a ≤ x := by change a.val ≤ i - 1; omega
    have hw := hm haw
    dsimp
    nlinarith [ha.1]
  · intro hau
    have hw := hm (show y ≤ a from hau)
    dsimp
    nlinarith [ha.1]

end SharpProbe
end

/-! ### SharpRoot -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The simultaneous margin is the smaller quadratic root in dimensions
at least three. The ordered prices contribute a separate obstruction in
dimension two. -/

def gap (d : ℕ) : ℝ :=
  if d = 2 then 1 / 2 else ((d : ℝ) - √((d : ℝ) ^ 2 - 4)) / 2

variable {d : ℕ} {δ : ℝ}

theorem root (hd : 3 ≤ d) : (d : ℝ) * gap d = 1 + gap d ^ 2 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) ^ 2 - 4 by nlinarith)
  rw [gap, if_neg (by omega)]
  nlinarith

theorem available (hd : 2 ≤ d) : Margin d (gap d) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    constructor <;> norm_num [gap]
  have h₃ : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d from h)
  have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) ^ 2 - 4 by nlinarith)
  have hl := Real.sqrt_nonneg ((d : ℝ) ^ 2 - 4)
  have hp : 0 < gap d := by
    rw [gap, if_neg (by omega)]
    nlinarith
  have hu : gap d ≤ 1 / 2 := by
    rw [gap, if_neg (by omega)]
    nlinarith
  have hr := root h
  exact ⟨hd, hp, hu, by nlinarith, hr.le⟩

theorem obstruction (hd : 2 ≤ d) {x w A B : ℝ}
    (ha : 0 ≤ A) (hab : A ≤ B) (hw : 0 ≤ w)
    (hp : A * x ≤ 1 - δ) (hf : B * w ≤ 1 - δ)
    (hy : 1 ≤ A * (x + w)) (hprev : (d : ℝ) - 2 ≤ B * x) :
    δ ≤ gap d := by
  have hq : δ ≤ A * w := by nlinarith
  have hs : δ ≤ 1 / 2 := by nlinarith
  rcases hd.eq_or_lt with h | h
  · subst d
    simpa [gap] using hs
  have hg := available hd
  by_contra! hlt
  have hδ := hg.pos.trans hlt
  have hb := ha.trans hab
  have hc : δ * ((d : ℝ) - 2) ≤ (1 - δ) ^ 2 :=
    calc
      _ ≤ A * w * (B * x) :=
        mul_le_mul hq hprev (sub_nonneg.mpr (by exact_mod_cast hd)) (by positivity)
      _ = A * x * (B * w) := by ring
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul hp hf (by positivity) (by linarith)
  have hp' : 0 < (δ - gap d) * ((d : ℝ) - δ - gap d) := by
    have he : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (by linarith) (by linarith [hg.half])
  nlinarith [root h]

end SharpProbe
end

/-! ### SharpStrict -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Strict positive spectra have arbitrarily small loss of margin. -/

variable {d i : ℕ} {J : Family} {δ ε η A : ℝ} {p : Fin d → ℝ}

def raiseBy (p : Fin d → ℝ) (η : ℝ) (a : Fin d) : ℝ :=
  p a + η * (a.val + 1 : ℝ)

theorem growth (hm : Monotone p) (hn : ∀ a, 0 ≤ p a) (he : 0 < η) :
    (∀ a, 0 < raiseBy p η a) ∧ StrictMono (raiseBy p η) := by
  constructor
  · intro a
    have := hn a
    unfold raiseBy
    positivity
  · intro a b h
    have hi : (a.val : ℝ) < b.val := by exact_mod_cast (show a.val < b.val from h)
    unfold raiseBy
    nlinarith [hm h.le]

theorem change (p : Fin d → ℝ) (a : Fin d) (he : 0 < η) :
    p a ≤ raiseBy p η a ∧ raiseBy p η a ≤ p a + d * η := by
  have hs : (a.val : ℝ) + 1 ≤ d := by
    exact_mod_cast (show a.val + 1 ≤ d from a.isLt)
  have h : (0 : ℝ) ≤ a.val := by positivity
  unfold raiseBy
  constructor <;> nlinarith

theorem FlagCut.raise (h : FlagCut J p δ) (he : 0 < η) (hu : d * η ≤ δ - ε) :
    FlagCut J (raiseBy p η) ε := by
  intro a b hab
  constructor
  · intro hj
    linarith [(h hab).1 hj, (change p a he).1, (change p b he).2]
  · intro hj
    have hi : (a.val : ℝ) < b.val := by exact_mod_cast (show a.val < b.val from hab)
    unfold raiseBy
    nlinarith [(h hab).2 hj]

theorem PointCut.raise (h : PointCut i p A δ) (ha : 0 ≤ A ∧ A ≤ 1)
    (he : 0 < η) (hu : d * η ≤ δ - ε) : PointCut i (raiseBy p η) A ε := by
  intro a
  obtain ⟨hl, hr⟩ := change p a he
  constructor
  · intro hi
    have hv := mul_le_mul_of_nonneg_left hr ha.1
    have hw := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ (d : ℝ) * η by positivity)
    linarith [(h a).1 hi]
  · intro hi
    exact ((h a).2 hi).trans (mul_le_mul_of_nonneg_left hl ha.1)

theorem pick_step (hd : 2 ≤ d) (he : ε < δ) :
    ∃ η : ℝ, 0 < η ∧ (d : ℝ) * η ≤ δ - ε := by
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(δ - ε) / d, div_pos (sub_pos.mpr he) hp, ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']

theorem mixed_spectrum (hd : 2 ≤ d) (hJ : Ideal d J) (i : ℕ) (he : ε < gap d) :
    ∃ c : Fin d → ℝ, ∃ A, (∀ a, 0 < c a) ∧ StrictMono c ∧
      (0 ≤ A ∧ A ≤ 1) ∧ PointCut i c A ε ∧ FlagCut J c ε := by
  obtain ⟨p, A, h⟩ := lay_out (available hd) hJ i
  obtain ⟨η, hp, hu⟩ := pick_step hd he
  obtain ⟨h₁, h₂⟩ := growth h.order h.nn hp
  exact ⟨_, A, h₁, h₂, h.price, h.point.raise h.price hp hu, h.flag.raise hp hu⟩

def flagGap (d : ℕ) : ℝ := 1 / (((d + 1) / 2 : ℕ) : ℝ)

theorem flag_spectrum (hd : 2 ≤ d) (hJ : Ideal d J) (he : ε < flagGap d) :
    ∃ c : Fin d → ℝ, (∀ a, 0 < c a) ∧ StrictMono c ∧ FlagCut J c ε := by
  obtain ⟨z, hz⟩ := chart hJ
  let K := (d + 1) / 2
  have hk : 1 ≤ K := by unfold K; omega
  have hk' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hk)
  have hg : 0 ≤ flagGap d := (div_pos one_pos hk').le
  have heq : (K : ℝ) * flagGap d ≤ 1 := by
    change (K : ℝ) * (1 / K) ≤ 1
    rw [mul_div_cancel₀ _ hk'.ne']
  let o : Fin d := ⟨0, by omega⟩
  obtain ⟨p, ho, hp, _⟩ := potential
    (no_debt z hg hk (by unfold K; omega) heq) o
  have hm := hp.mono hz hg
  have hn (a : Fin d) : 0 ≤ p a := ho ▸ hm (show o ≤ a from Nat.zero_le a.val)
  obtain ⟨η, ht, hu⟩ := pick_step hd he
  obtain ⟨h₁, h₂⟩ := growth hm hn ht
  exact ⟨_, h₁, h₂, (hp.flag hz hg).raise ht hu⟩

end SharpProbe
end

/-! ### SharpCorner -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! An explicit least favourable cut. The first d - 1 points are kept
and the only kept flag is the last adjacent pair. -/

variable {d : ℕ} {δ A B : ℝ} {c : Fin d → ℝ}

def corner (d : ℕ) : Family := fun a b => a + 1 = b ∧ b + 1 = d

theorem corner_ideal (d : ℕ) : Ideal d (corner d) := by
  intro a b k h ha hk hh hb hj
  unfold corner at *
  omega

theorem left_span (hn : ∀ a, 0 ≤ c a) (hf : FlagCut (corner d) c δ)
    (n : ℕ) (h : n + 1 < d) : (n : ℝ) ≤ c ⟨n, by omega⟩ := by
  induction n with
  | zero => simpa using hn ⟨0, by omega⟩
  | succ n ih =>
    let x : Fin d := ⟨n, by omega⟩
    let y : Fin d := ⟨n + 1, by omega⟩
    have hx : x < y := Nat.lt_succ_self n
    have hj : ¬corner d n (n + 1) := by unfold corner; omega
    have hw : 1 ≤ c y - c x := (hf hx).2 hj
    have hh : (n : ℝ) ≤ c x := ih (by omega)
    change ((n + 1 : ℕ) : ℝ) ≤ c y
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem mixed_limit (hd : 2 ≤ d) (hn : ∀ a, 0 ≤ c a) (hm : Monotone c)
    (ha : 0 ≤ A) (hab : A ≤ B) (hp : PointCut (d - 1) c A δ)
    (hf : FlagCut (corner d) (fun a => B * c a) δ) : δ ≤ gap d := by
  let x : Fin d := ⟨d - 2, by omega⟩
  let y : Fin d := ⟨d - 1, by omega⟩
  have hx : x < y := by change d - 2 < d - 1; omega
  have hb := ha.trans hab
  have hh : ∀ a, 0 ≤ B * c a := fun a => mul_nonneg hb (hn a)
  have hspan : ((d - 2 : ℕ) : ℝ) ≤ B * c x := left_span hh hf _ (by omega)
  rw [Nat.cast_sub hd, Nat.cast_ofNat] at hspan
  have hj : corner d x.val y.val := by
    change d - 2 + 1 = d - 1 ∧ d - 1 + 1 = d
    omega
  have hw : B * c y - B * c x ≤ 1 - δ := (hf hx).1 hj
  refine obstruction hd (x := c x) (w := c y - c x) ha hab
    (sub_nonneg.mpr (hm hx.le)) ((hp x).1 hx) ?_ ?_ hspan
  · linarith
  · have hy := (hp y).2 le_rfl
    linarith

end SharpProbe
end

/-! ### SharpBand -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Flag-only sharpness by sliding windows. -/

variable {d t : ℕ} {δ : ℝ} {c : Fin d → ℝ}

def band (t : ℕ) : Family := fun a b => b ≤ a + t

theorem band_ideal (d t : ℕ) : Ideal d (band t) := by
  intro a b k h ha hk hh _ hj
  unfold band at *
  omega

theorem window_sum (ht : 0 < t) (hd : t + t < d) (hf : FlagCut (band t) c δ)
    (n : ℕ) (h : n ≤ t) :
    (n : ℝ) * δ ≤ c ⟨t + n, by omega⟩ - c ⟨t, by omega⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x : Fin d := ⟨n, by omega⟩
    let y : Fin d := ⟨t + n, by omega⟩
    let w : Fin d := ⟨t + (n + 1), by omega⟩
    have hy : x < y := by change n < t + n; omega
    have hw : x < w := by change n < t + (n + 1); omega
    have hj : band t n (t + n) := by unfold band; omega
    have hn : ¬band t n (t + (n + 1)) := by unfold band; omega
    have hi : c y - c x ≤ 1 - δ := (hf hy).1 hj
    have ho : 1 ≤ c w - c x := (hf hw).2 hn
    have hp : (n : ℝ) * δ ≤ c y - c ⟨t, by omega⟩ := ih (by omega)
    change ((n + 1 : ℕ) : ℝ) * δ ≤ c w - c ⟨t, by omega⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem band_bound (ht : 0 < t) (hd : t + t < d) (hf : FlagCut (band t) c δ) :
    ((t : ℝ) + 1) * δ ≤ 1 := by
  have hs := window_sum ht hd hf t le_rfl
  let x : Fin d := ⟨t, by omega⟩
  let y : Fin d := ⟨t + t, by omega⟩
  have hy : x < y := by change t < t + t; omega
  have hh := (hf hy).1 (show band t t (t + t) from le_rfl)
  change c ⟨t + t, _⟩ - c ⟨t, _⟩ ≤ _ at hh
  linarith

def hardBand (d : ℕ) : Family := band (max 1 ((d - 1) / 2))

theorem flag_limit (hd : 2 ≤ d) (hm : Monotone c)
    (hf : FlagCut (hardBand d) c δ) : δ ≤ flagGap d := by
  rcases hd.eq_or_lt with he | he
  · subst d
    let x : Fin 2 := ⟨0, by decide⟩
    let y : Fin 2 := ⟨1, by decide⟩
    have hxy : x < y := by decide
    have hh := (hf hxy).1 (by unfold hardBand band; decide)
    norm_num [flagGap]
    linarith [hm hxy.le]
  let t := max 1 ((d - 1) / 2)
  have ht : 0 < t := by unfold t; omega
  have hs := band_bound ht (by unfold t; omega) hf
  have hk : (d + 1) / 2 = t + 1 := by unfold t; omega
  rw [flagGap, hk, Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity)]
  linarith

end SharpProbe
end
