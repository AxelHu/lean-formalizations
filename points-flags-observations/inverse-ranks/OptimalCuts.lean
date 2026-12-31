import ClippedSegments
import OrderedPrices
import PriceGeometry
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

/-! ### ProfileCosts -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Write missing edges of the interval graph with a cost d+1.
No shortest path to an earlier vertex, to a selected endpoint or
around a zero-cost circuit can use such an edge. -/

variable {d i : ℕ} {J : Family} {δ A : ℝ} {p : Fin d → ℝ}
variable {a b x y o : Fin d}

def tax (J : Family) (δ : ℝ) (a b : Fin d) : ℝ :=
  if a < b then
    if J a.val b.val then 1 - δ else d + 1
  else if b < a ∧ ¬ J b.val a.val then -1 else 0

structure Interior (i : ℕ) (o x y : Fin d) : Prop where
  first : o.val = 0
  before : x.val + 1 = i
  after : y.val = i

def Cross (i : ℕ) (J : Family) (o x y : Fin d) :=
  Interior i o x y ∧ J x.val y.val

theorem Interior.order (h : Interior i o x y) : x < y := by
  have := h.before
  have := h.after
  change x.val < y.val
  omega

theorem backward (hab : a ≤ b) (J : Family) (δ : ℝ) : tax J δ b a ≤ 0 := by
  rw [tax, if_neg (not_lt.mpr hab)]
  split <;> norm_num

theorem initial_cost (J : Family) (h : δ ≤ 1) (a b : Fin d) :
    -1 ≤ tax J δ a b := by
  unfold tax
  have : (0:ℝ) ≤ d := by positivity
  split_ifs <;> linarith

theorem walk_lower (J : Family) (h : δ ≤ 1) (l : List (Fin d)) (y : Fin d) :
    -(l.length : ℝ) ≤ run (tax J δ) l y := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    rw [run, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [initial_cost J h a (l.headD y)]

theorem control (hm : Monotone p) (hf : FlagCut J p δ) (a b : Fin d) :
    p b - p a ≤ tax J δ a b ∨ tax J δ a b = d+1 := by
  unfold tax
  split
  next h =>
    split
    · exact Or.inl ((hf h).1 ‹_›)
    · exact Or.inr rfl
  next h =>
    left
    split
    next he => linarith [(hf he.1).2 he.2]
    exact sub_nonpos.mpr (hm (le_of_not_gt h))

theorem walk_control (hm : Monotone p) (hf : FlagCut J p δ) (h : δ ≤ 1)
    (l : List (Fin d)) (y : Fin d) :
    p y - p (l.headD y) ≤ run (tax J δ) l y ∨
    (d:ℝ)+2 - l.length ≤ run (tax J δ) l y := by
  induction l with
  | nil => left; simp [run]
  | cons a l ih =>
    rw [List.headD_cons, run, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases control hm hf a (l.headD y) with ha | ha
    · rcases ih with ih | ih
      · left; linarith
      right; linarith [initial_cost J h a (l.headD y)]
    right; linarith [walk_lower J h l y]

theorem travel (hm : Monotone p) (hf : FlagCut J p δ) (h : δ ≤ 1)
    {l : List (Fin d)} (hl : l ∈ paths x y) (hy : p y - p x ≤ 1) :
    p y - p x ≤ run (tax J δ) l y := by
  rcases walk_control hm hf h l y with he | he
  · rwa [hl.2] at he
  have hn : l.length ≤ d := by simpa using hl.1.length_le_card
  have hw : (l.length : ℝ) ≤ d := by exact_mod_cast hn
  linarith

theorem ordered_potential (hp : Feasible (tax J δ) p) :
    Monotone p ∧ FlagCut J p δ := by
  constructor
  · intro a b h
    linarith [hp b a, backward h J δ]
  intro a b h
  constructor
  · intro hj
    have hh := hp a b
    rw [tax, if_pos h, if_pos hj] at hh
    linarith
  intro hj
  have hh := hp b a
  rw [tax, if_neg (not_lt.mpr h.le), if_pos ⟨h, hj⟩] at hh
  linarith

theorem spread_range (hm : Monotone p) (hf : FlagCut J p δ) (h : δ ≤ 1) :
    Spread δ (Set.range p) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rcases lt_or_ge a b with hab | hab
  · by_cases hj : J a.val b.val
    · exact Or.inl ((hf hab).1 hj)
    exact Or.inr ((hf hab).2 hj)
  exact Or.inl (by linarith [hm hab])

end GapProfile
end

/-! ### ProfileTests -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A finite family of non-strict tests for the closed problem. -/

variable {d i : ℕ} {J : Family} {δ A : ℝ} {p : Fin d → ℝ}
variable {a b x y o : Fin d}

structure Tests (d i : ℕ) (J : Family) (δ : ℝ) : Prop where
  cycles : NoDebt (tax (d := d) J δ)
  joint : ∀ ⦃o x y : Fin d⦄, Cross i J o x y →
    ∀ l ∈ paths x y, ∀ r ∈ paths x o,
      δ ≤ run (tax J δ) l y ∧
      δ * (-run (tax J δ) r o) ≤ (1-δ) * run (tax J δ) l y

theorem inside_bound (h : Layout i J p A δ) (hx : x.val < i)
    (hy : i ≤ y.val) (hl : δ ≤ 1) :
    δ ≤ p y - p x ∧ δ * p x ≤ (1-δ) * (p y - p x) := by
  have ha := (h.point x).1 hx
  have hb := (h.point y).2 hy
  have hz := h.price
  have hu := h.nn y
  have ht : 1 ≤ p y := by nlinarith
  have hpos : 0 < A := lt_of_le_of_ne hz.1 fun he => by rw [← he] at hb; linarith
  have hf : p x ≤ (1-δ)*p y := by
    apply le_of_mul_le_mul_left _ hpos
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]
  have hm := h.order (show x ≤ y by change x.val ≤ y.val; omega)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hz.2 (sub_nonneg.mpr hm)]
  linarith

theorem check_layout (h : Layout i J p A δ) (hp : 0 ≤ δ) (hl : δ ≤ 1) :
    Tests d i J δ := by
  constructor
  · intro l y hn he
    simpa using travel h.order h.flag hl (l := l) (x := y) (y := y) ⟨hn, he⟩
      (by linarith)
  intro o x y hc l hL r hR
  have hx := hc.1.before
  have hy := hc.1.after
  obtain ⟨hu, hr⟩ := inside_bound h (x := x) (y := y) (by omega) (by omega) hl
  have hU := travel h.order h.flag hl hL (by linarith [(h.flag hc.1.order).1 hc.2])
  have hox : o ≤ x := by change o.val ≤ x.val; rw [hc.1.first]; exact Nat.zero_le _
  have hW := travel h.order h.flag hl hR (by linarith [h.order hox])
  refine ⟨hu.trans hU, ?_⟩
  apply le_trans _ (hr.trans (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hl)))
  exact mul_le_mul_of_nonneg_left (by linarith [h.nn o]) hp

theorem arrange_inside (h : Interior i o x y) (hm : Monotone p) (hf : FlagCut J p δ)
    (hu : δ ≤ p y - p x) (hr : δ * (p x - p o) ≤ (1-δ) * (p y - p x)) :
    ∃ q : Fin d → ℝ, ∃ A, Layout i J q A δ := by
  obtain ⟨A, t, ht, ha, hb, he⟩ := price_step hu hr
  refine ⟨fun a => p a + (t-p x), A, fun _ _ hab => by linarith [hm hab],
    ?_, ha, ?_, hf.shift _⟩
  · intro a
    have ho : o ≤ a := by change o.val ≤ a.val; rw [h.first]; exact Nat.zero_le _
    linarith [hm ho]
  intro a
  have hx := h.before
  have hy := h.after
  constructor
  · intro h₁
    have hg := hm (show a ≤ x by change a.val ≤ x.val; omega)
    dsimp
    nlinarith [ha.1]
  intro h₂
  have hg := hm (show y ≤ a by change y.val ≤ a.val; omega)
  dsimp
  linarith [mul_le_mul_of_nonneg_left hg ha.1]

theorem with_crossing (hs : Tests d i J δ) (hc : Cross i J o x y) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  obtain ⟨p, hx, hf, ht⟩ := potential hs.cycles x
  obtain ⟨hm, hflag⟩ := ordered_potential hf
  obtain ⟨l, hl, _, hL⟩ := ht y
  obtain ⟨r, hr, _, hR⟩ := ht o
  apply arrange_inside hc.1 hm hflag
  · rw [hx, sub_zero, hL]
    exact (hs.joint hc l hl r hr).1
  rw [hx, zero_sub, sub_zero, hL, hR]
  exact (hs.joint hc l hl r hr).2

end GapProfile
end

/-! ### ProfileLayout -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! At a break the two sides can be moved apart, without changing a
selected flag interval. -/

variable {d i : ℕ} {J : Family} {δ : ℝ} {p : Fin d → ℝ} {o x y : Fin d}

def part (p : Fin d → ℝ) (i : ℕ) (L : ℝ) (a : Fin d) :=
  p a + if a.val < i then 0 else L

theorem no_crossing (hJ : Ideal d J) (hi : Interior i o x y) (hn : ¬ J x.val y.val)
    (hm : Monotone p) (hf : FlagCut J p δ) {L : ℝ} (hL : 0 ≤ L) :
    Monotone (part p i L) ∧ FlagCut J (part p i L) δ := by
  have aux (a b : Fin d) (hab : a < b) :
      0 ≤ (part p i L b - part p i L a) - (p b - p a) ∧
      (J a.val b.val → part p i L b - part p i L a = p b - p a) := by
    unfold part
    have hx := hi.before
    have hy := hi.after
    have ha : a.val < b.val := hab
    split_ifs with hb hl hu
    · simp
    · omega
    · refine ⟨by linarith, fun hj => ?_⟩
      exact (hn (hJ (by omega) hi.order (by omega) b.isLt hj)).elim
    simp
  constructor
  · intro a b h
    rcases h.eq_or_lt with rfl | ht
    · exact le_rfl
    exact (by linarith [(aux a b ht).1, hm h])
  intro a b h
  constructor
  · intro hj
    rw [(aux a b h).2 hj]
    exact (hf h).1 hj
  intro hj
  linarith [(hf h).2 hj, (aux a b h).1]

theorem at_break (hs : Tests d i J δ) (hJ : Ideal d J) (hp : 0 ≤ δ) (hu : δ < 1)
    (hi : Interior i o x y) (hn : ¬ J x.val y.val) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  obtain ⟨p, _, hf, _⟩ := potential hs.cycles x
  obtain ⟨hm, hflag⟩ := ordered_potential hf
  let L := max δ (δ * (p x - p o) / (1 - δ))
  have hl : δ ≤ L := le_max_left _ _
  have hh : δ*(p x - p o) ≤ L * (1-δ) :=
    (div_le_iff₀ (sub_pos.mpr hu)).mp (le_max_right _ _)
  obtain ⟨h₁, h₂⟩ := no_crossing hJ hi hn hm hflag (le_trans hp hl)
  have hx := hi.before
  have hy := hi.after
  have ho := hi.first
  have he : part p i L y - part p i L x ≥ L := by
    simp only [part, if_neg (show ¬y.val < i by omega), if_pos (show x.val < i by omega)]
    linarith [hm hi.order.le]
  apply arrange_inside hi h₁ h₂ (by linarith)
  have he' : part p i L x - part p i L o = p x - p o := by
    simp [part, show x.val < i by omega, show o.val < i by omega]
  rw [he', mul_comm (1-δ)]
  exact hh.trans (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu.le))

theorem at_end (hs : Tests d i J δ) (hd : 2 ≤ d) (hu : δ ≤ 1)
    (hi : i = 0 ∨ d ≤ i) : ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  let o : Fin d := ⟨0, by omega⟩
  obtain ⟨p, ho, hp, _⟩ := potential hs.cycles o
  obtain ⟨hm, hf⟩ := ordered_potential hp
  have hnn (a : Fin d) : 0 ≤ p a := ho ▸ hm (show o ≤ a from Nat.zero_le _)
  let A : ℝ := if i = 0 then 1 else 0
  have ha : 0 ≤ A ∧ A ≤ 1 := by unfold A; split <;> norm_num
  refine ⟨fun a => p a + 1, A, fun _ _ hab => by linarith [hm hab],
    fun a => by linarith [hnn a], ha, ?_, hf.shift 1⟩
  intro a
  rcases hi with rfl | hi
  · simp [A, hnn]
  have h : a.val < i := by omega
  simp [A, show i ≠ 0 by omega, h, not_le.mpr h, hu]

theorem Tests.layout (hs : Tests d i J δ) (hd : 2 ≤ d)
    (hJ : Ideal d J) (hp : 0 ≤ δ) (hu : δ < 1) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  by_cases hend : i = 0 ∨ d ≤ i
  · exact at_end hs hd hu.le hend
  let o : Fin d := ⟨0, by omega⟩
  let x : Fin d := ⟨i - 1, by omega⟩
  let y : Fin d := ⟨i, by omega⟩
  have hi : Interior i o x y := ⟨rfl, by change i-1+1 = i; omega, rfl⟩
  by_cases hn : J x.val y.val
  · exact with_crossing hs ⟨hi, hn⟩
  exact at_break hs hJ hp hu hi hn

end GapProfile
end

/-! ### ProfileTight -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Tight paths are words in the two signed steps. Their integer part
and discount count describe their cost at every other trial margin. -/

variable {d : ℕ} {J : Family} {δ : ℝ} {p : Fin d → ℝ}

theorem exact_route (hp : Feasible (tax J δ) p) (hu : δ ≤ 1)
    {l : List (Fin d)} {y : Fin d}
    (ht : p y - p (l.headD y) = run (tax J δ) l y)
    (hs : run (tax J δ) l y < (d:ℝ)+2-l.length) :
    ∃ w, Route δ (Set.range p) (p (l.headD y)) (p y) w ∧ w.length ≤ l.length ∧
      ∀ t, run (tax J t) l y = total t w := by
  induction l with
  | nil =>
    exact ⟨[], Route.nil (Set.mem_range_self _), le_rfl, fun t => by
      simp [run, total, net, forward]⟩
  | cons a l ih =>
    let b := l.headD y
    have hh := hp a b
    have hr := hp.travel l y
    change p y ≤ p b + _ at hr
    rw [run, List.headD_cons] at ht
    rw [run, List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    change p y - p a = tax J δ a b + _ at ht
    have he : p b - p a = tax J δ a b := by linarith
    have hg : p y - p b = run (tax J δ) l y := by linarith
    have hw : tax J δ a b < d+1 := by
      unfold b
      linarith [walk_lower J hu l y]
    obtain ⟨w, hv, hl, hc⟩ := ih hg (by linarith [initial_cost J hu a (l.headD y)])
    have next_step {e : Bool} (ha : ∀ t, tax J t a b = step t e) :
        ∃ r, Route δ (Set.range p) (p a) (p y) r ∧ r.length ≤ (a :: l).length ∧
          ∀ t, run (tax J t) (a :: l) y = total t r := by
      refine ⟨e :: w, hv.cons (Set.mem_range_self a) ?_, Nat.succ_le_succ hl, ?_⟩
      · change p a + step δ e = p b
        linarith [ha δ]
      intro t
      rw [run, hc, total_cons]
      exact congrArg (· + total t w) (ha t)
    rw [List.headD_cons]
    by_cases h : a < b
    · have h₁ : J a.val b.val := by
        by_contra hn
        simp [tax, h, hn] at hw
      exact next_step (e := true) (fun t => by simp [tax, h, h₁, step])
    by_cases h' : b < a ∧ ¬ J b.val a.val
    · exact next_step (e := false) (fun t => by simp [tax, h, h', step])
    have ha (t : ℝ) : tax J t a b = 0 := by rw [tax, if_neg h, if_neg h']
    have ha' : p a = p (l.headD y) := by
      change p a = p b
      linarith [ha δ]
    refine ⟨w, ha'.symm ▸ hv, Nat.le_succ_of_le hl, ?_⟩
    intro t
    rw [run, hc, ha t, zero_add]

theorem short_route (hp : Feasible (tax J δ) p) (hu : δ ≤ 1)
    {l : List (Fin d)} {x y : Fin d} (hl : l ∈ paths x y)
    (ht : p y - p x = run (tax J δ) l y) (hs : p y - p x ≤ 1) :
    ∃ w, Route δ (Set.range p) (p x) (p y) w ∧ w.length ≤ l.length ∧
      ∀ t, run (tax J t) l y = total t w := by
  have hn : l.length ≤ d := by simpa using hl.1.length_le_card
  have hw : (l.length : ℝ) ≤ d := by exact_mod_cast hn
  obtain ⟨w, hv, hm, he⟩ := exact_route hp hu (l := l) (y := y)
    (by rwa [hl.2]) (by linarith)
  rw [hl.2] at hv
  exact ⟨w, hv, hm, he⟩

theorem moving_cycle (h : NoDebt (tax (d := d) J δ)) (hl : 0 < δ) (hu : δ ≤ 1)
    (a : Fin d) (l : List (Fin d)) (hp : l ∈ paths a a)
    (he : run (tax J δ) l a = 0)
    (ht : ¬ ∀ t : ℝ, run (tax J t) l a = 0) :
    Reciprocal d δ := by
  obtain ⟨p, _, hf, _⟩ := potential h a
  obtain ⟨hm, hF⟩ := ordered_potential hf
  obtain ⟨w, hw, hw', hall⟩ := short_route hf hu hp (by linarith) (by linarith)
  have hd : 0 < forward w := by
    by_contra! hn
    have hz : forward w = 0 := by omega
    apply ht
    intro t
    rw [hall δ, total, hz, Nat.cast_zero, mul_zero, sub_zero] at he
    rw [hall t, total, hz, Nat.cast_zero, mul_zero, sub_zero, he]
  have hn : l.length ≤ d := by simpa using hp.1.length_le_card
  exact (close_or_unit hw hl (spread_range hm hF hu) hd).more (hw'.trans hn)

end GapProfile
end

/-! ### ProfileScore -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The quantity being classified is a supremum over genuine positive
strict spectra, with the original two ordered prices allowed. Strict
margin below one avoids any endpoint convention for the empty set. -/

variable {d i : ℕ} {J : Family} {δ ε : ℝ}

def Menu (d i : ℕ) (J : Family) : Set ℝ :=
  {t | 0 ≤ t ∧ t < 1 ∧ ∃ s : Spectrum d, ∃ A B, 0 ≤ A ∧ A ≤ B ∧
    Separates (s.cost.quote A B) (columns d i J) t}

def bestGap (d i : ℕ) (J : Family) := sSup (Menu d i J)

theorem from_layout (hd : 2 ≤ d) (he : 0 ≤ ε) (h : ε < δ) (ht : ε < 1)
    {p : Fin d → ℝ} {A : ℝ} (hl : Layout i J p A δ) : ε ∈ Menu d i J := by
  obtain ⟨η, hp, hu⟩ := pick_step hd h
  obtain ⟨h₁, h₂⟩ := growth hl.order hl.nn hp
  let s : Spectrum d := ⟨_, h₁, h₂⟩
  refine ⟨he, ht, s, A, 1, hl.price.1, hl.price.2, ?_⟩
  unfold Spectrum.cost
  apply (charges_iff _ _).mpr
  constructor
  · exact hl.point.raise hl.price hp hu
  simpa only [one_mul] using hl.flag.raise hp hu

theorem to_layout (h : δ ∈ Menu d i J) :
    ∃ p : Fin d → ℝ, ∃ A, Layout i J p A δ := by
  obtain ⟨_, _, s, A, B, ha, hb, hs⟩ := h
  unfold Spectrum.cost at hs
  obtain ⟨hp, hf⟩ := (charges_iff _ _).mp hs
  have he : 0 ≤ B := ha.trans hb
  refine ⟨fun a => B * s.exponent a, A/B,
    fun _ _ hk => mul_le_mul_of_nonneg_left (s.inc.monotone hk) he,
    fun a => mul_nonneg he (s.pos a).le, ⟨div_nonneg ha he, ?_⟩, ?_, hf⟩
  · rcases he.eq_or_lt with h | h
    · simp [← h]
    exact (div_le_iff₀ h).mpr (by simpa using hb)
  intro a
  have hh : A/B * (B*s.exponent a) = A * s.exponent a := by
    rcases he.eq_or_lt with h | h
    · have hh : A = 0 := by linarith
      simp [hh]
    rw [← mul_assoc, div_mul_cancel₀ _ h.ne']
  simp only [hh]
  exact hp a

theorem to_tests (h : δ ∈ Menu d i J) : Tests d i J δ := by
  obtain ⟨_, _, hl⟩ := to_layout h
  exact check_layout hl h.1 h.2.1.le

theorem menu_bdd (d i : ℕ) (J : Family) : BddAbove (Menu d i J) :=
  ⟨1, fun _ h => h.2.1.le⟩

theorem less_best (h : δ ∈ Menu d i J) : δ ≤ bestGap d i J :=
  le_csSup (menu_bdd _ _ _) h

theorem zero_item (hd : 2 ≤ d) (hJ : Ideal d J) (i : ℕ) : 0 ∈ Menu d i J := by
  obtain ⟨_, _, hl⟩ := lay_out (available hd) hJ i
  exact from_layout hd le_rfl (available hd).pos zero_lt_one hl

theorem best_bounds (hd : 2 ≤ d) (hJ : Ideal d J) (i : ℕ) :
    gap d ≤ bestGap d i J ∧ bestGap d i J ≤ 1 := by
  have hn : (Menu d i J).Nonempty := ⟨0, zero_item hd hJ i⟩
  refine ⟨?_, csSup_le hn (fun _ h => h.2.1.le)⟩
  by_contra! ht
  obtain ⟨t, h₁, h₂⟩ := exists_between ht
  have hm := available hd
  obtain ⟨_, _, hl⟩ := lay_out hm hJ i
  exact not_lt_of_ge (less_best (from_layout hd
    (le_trans (less_best (zero_item hd hJ i)) h₁.le) h₂ (by linarith [hm.half]) hl)) h₁

theorem test_upper (hd : 2 ≤ d) (hJ : Ideal d J) (h₁ : 0 ≤ δ) (h₂ : δ < 1)
    (h : Tests d i J δ) : δ ≤ bestGap d i J := by
  obtain ⟨_, _, hl⟩ := h.layout hd hJ h₁ h₂
  by_contra! ht
  obtain ⟨t, ht, hu⟩ := exists_between ht
  have hm := less_best (zero_item hd hJ i)
  exact (not_le.mpr ht) (less_best (from_layout hd (hm.trans ht.le) hu (hu.trans h₂) hl))

end GapProfile
end

/-! ### ProfileBoundary -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Equality is required only in the closed system at the supremum.
A permanently zero cycle cannot witness its boundary. -/

open Filter Topology

variable {d i : ℕ} {J : Family} {δ : ℝ}

theorem cost_continuous (J : Family) (l : List (Fin d)) (y : Fin d) :
    Continuous (fun t => run (tax J t) l y) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    have hu : Continuous (fun t => tax J t a (l.headD y)) := by
      unfold tax
      split_ifs <;> first | exact continuous_const | exact continuous_const.sub continuous_id
    exact hu.add ih

theorem optimal_tests (hd : 2 ≤ d) (hJ : Ideal d J) (i : ℕ) :
    Tests d i J (bestGap d i J) := by
  have hn : (Menu d i J).Nonempty := ⟨0, zero_item hd hJ i⟩
  have ht : bestGap d i J ∈ closure (Menu d i J) :=
    (isLUB_csSup hn (menu_bdd _ _ _)).mem_closure hn
  constructor
  · intro l y h₁ h₂
    exact closure_minimal (fun _ h => (to_tests h).cycles l y h₁ h₂)
      (isClosed_le continuous_const (cost_continuous J l y)) ht
  intro o x y hc l hl r hr
  refine ⟨closure_minimal (fun _ h => ((to_tests h).joint hc l hl r hr).1)
    (isClosed_le continuous_id (cost_continuous J l y)) ht, ?_⟩
  exact closure_minimal (fun _ h => ((to_tests h).joint hc l hl r hr).2)
    (isClosed_le (continuous_id.mul (cost_continuous J r o).neg)
      ((continuous_const.sub continuous_id).mul (cost_continuous J l y))) ht

def Active (d i : ℕ) (J : Family) (δ : ℝ) :=
  ∃ o x y : Fin d, Cross i J o x y ∧
    ∃ l ∈ paths x y, ∃ r ∈ paths x o,
    (δ = run (tax J δ) l y ∨ δ * (-run (tax J δ) r o) = (1-δ) * run (tax J δ) l y)

theorem open_cycles (hs : Tests d i J δ) (hp : 0 < δ) (hu : δ ≤ 1)
    (hn : ¬ Reciprocal d δ) :
    ∀ᶠ t in 𝓝 δ, NoDebt (tax (d := d) J t) := by
  suffices h : ∀ᶠ t in 𝓝 δ, ∀ y : Fin d, ∀ l ∈ paths y y, 0 ≤ run (tax J t) l y from
    h.mono fun _ hh l y h₁ h₂ => hh y l ⟨h₁, h₂⟩
  refine eventually_all.mpr fun y => (finite_paths y y).eventually_all.mpr ?_
  intro l hl
  by_cases he : ∀ t, run (tax J t) l y = 0
  · exact Eventually.of_forall fun _ => (he _).ge
  have hz : 0 < run (tax J δ) l y :=
    lt_of_le_of_ne (hs.cycles l y hl.1 hl.2) fun h =>
      hn (moving_cycle hs.cycles hp hu y l hl h.symm he)
  exact (continuousAt_const.eventually_lt
    (cost_continuous J l y).continuousAt hz).mono fun _ h => h.le

theorem open_joint (hs : Tests d i J δ) (ha : ¬ Active d i J δ) :
    ∀ᶠ t in 𝓝 δ, ∀ o x y : Fin d, Cross i J o x y →
      ∀ l ∈ paths x y, ∀ r ∈ paths x o,
        t ≤ run (tax J t) l y ∧ t * (-run (tax J t) r o) ≤ (1-t) * run (tax J t) l y := by
  refine eventually_all.mpr fun o => eventually_all.mpr fun x =>
    eventually_all.mpr fun y => eventually_all.mpr fun hc =>
    (finite_paths x y).eventually_all.mpr fun l hl =>
    (finite_paths x o).eventually_all.mpr fun r hr => ?_
  obtain ⟨h₁, h₂⟩ := hs.joint hc l hl r hr
  have h₃ := h₁.lt_of_ne fun e => ha ⟨o, x, y, hc, l, hl, r, hr, Or.inl e⟩
  have h₄ := h₂.lt_of_ne fun e => ha ⟨o, x, y, hc, l, hl, r, hr, Or.inr e⟩
  have hL := (cost_continuous J l y).continuousAt (x := δ)
  have hR := (cost_continuous J r o).continuousAt (x := δ)
  have hA := continuousAt_id.eventually_lt hL h₃
  have hB := (continuousAt_id.mul hR.neg).eventually_lt
    ((continuousAt_const.sub continuousAt_id).mul hL) h₄
  exact (hA.and hB).mono fun _ h => ⟨h.1.le, h.2.le⟩

theorem active_boundary (hd : 2 ≤ d) (hJ : Ideal d J) (he : δ = bestGap d i J)
    (hu : δ < 1) (hn : ¬ Reciprocal d δ) : Active d i J δ := by
  have hs : Tests d i J δ := he.symm ▸ optimal_tests hd hJ i
  have hp : 0 < δ := he.symm ▸ (available hd).pos.trans_le (best_bounds hd hJ i).1
  by_contra ha
  have hT : ∀ᶠ t in 𝓝 δ, Tests d i J t :=
    ((open_cycles hs hp hu.le hn).and (open_joint hs ha)).mono
      fun _ h => ⟨h.1, fun {_ _ _} => h.2 _ _ _⟩
  have hU : ∀ᶠ t in 𝓝 δ, t < 1 := continuousAt_id.eventually_lt continuousAt_const hu
  have hL : ∀ᶠ t in 𝓝[>] δ, δ < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hl, h⟩ := (hL.and ((hU.and hT).filter_mono nhdsWithin_le_nhds)).exists
  exact not_lt_of_ge (test_upper hd hJ (hp.trans ht).le hl h) (by rwa [← he])

end GapProfile
end
