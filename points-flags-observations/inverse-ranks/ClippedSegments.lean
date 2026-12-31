import WalkPotentials
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ### ProfileSlice -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Slice a list of signed segments at one integer level of the cumulative
sign. On any initial segment the sliced sum is just the increment of
a zero-one function. No topological winding argument is needed. -/

structure Leg where
  lo : ℝ
  hi : ℝ
  sign : ℤ

namespace Leg

def weight (e : Leg) : ℝ := e.sign * (e.hi - e.lo)

def proper (δ : ℝ) (e : Leg) : Prop :=
  (e.sign = 1 ∧ e.hi - e.lo = 1 - δ) ∨
    (e.sign = -1 ∧ e.hi - e.lo = 1) ∨
    (e.sign = 1 ∧ e.hi - e.lo = 1)

def gate (j n : ℤ) : ℤ := if j ≤ n then 1 else 0

def tally (f : Leg → Prop) (l : List Leg) : ℤ :=
  (l.map fun e => if f e then e.sign else 0).sum

def slice (j : ℤ) : List Leg → List Leg
  | [] => []
  | e :: l =>
      let tail := slice (j - e.sign) l
      if gate j e.sign = gate j 0 then tail else e :: tail

variable {l : List Leg} {δ : ℝ} {e : Leg} {f : Leg → Prop}

theorem slice_bound (j : ℤ) (l : List Leg) :
    (slice j l).length ≤ l.length ∧ ∀ e ∈ slice j l, e ∈ l := by
  induction l generalizing j with
  | nil => simp [slice]
  | cons a l ih =>
    obtain ⟨h, hh⟩ := ih (j-a.sign)
    simp only [slice]
    split
    · exact ⟨le_trans h (Nat.le_succ _), fun e he => List.mem_cons_of_mem _ (hh e he)⟩
    refine ⟨Nat.succ_le_succ h, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (hh e he)

theorem tally_zero (h : ∀ e ∈ l, ¬ f e) : tally f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simpa [tally, h.1] using ih h.2

theorem through (j : ℤ) (h : ∀ e ∈ l, proper δ e)
    (hf : l.Pairwise fun a b => f b → f a) :
    tally f (slice j l) = gate j (tally f l) - gate j 0 := by
  induction l generalizing j with
  | nil => simp [slice, tally]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hf
    have t := ih (j-a.sign) hl h₂
    by_cases hp : f a
    · have hs : a.sign = 1 ∨ a.sign = -1 := by
        rcases ha with h | h | h <;> simp [h.1]
      have he : tally f (a :: l) = a.sign + tally f l := by simp [tally, hp]
      rw [he]
      simp only [slice]
      have hstep : gate (j-a.sign) (tally f l) = gate j (a.sign + tally f l) := by
        unfold gate
        split <;> split <;> omega
      have hs' : gate (j-a.sign) 0 = gate j a.sign := by
        simp [gate]
      rw [hstep, hs'] at t
      split
      · omega
      have hc : tally f (a :: slice (j-a.sign) l) =
          a.sign + tally f (slice (j-a.sign) l) := by simp [tally, hp]
      rw [hc]
      have hj : gate j a.sign ≠ gate j 0 := by assumption
      have hmove : gate j a.sign - gate j 0 = a.sign := by
        unfold gate at hj ⊢
        split_ifs at * <;> omega
      omega
    have hn : ∀ e ∈ a :: l, ¬ f e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hp
      exact fun h' => hp (h₁ _ he h')
    rw [tally_zero hn, sub_self]
    exact tally_zero (fun b hb => hn b ((slice_bound j _).2 b hb))

end Leg

end GapProfile
end

/-! ### ProfileCrossing -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A finite first-moment identity. A list having zero signed crossings
at all cuts has zero total signed length. -/

namespace Leg
open Finset

def Initial (K : ℝ → Prop) := ∀ ⦃u v : ℝ⦄, u ≤ v → K v → K u

def side (F : Leg → ℝ) (l : List Leg) (K : ℝ → Prop) :=
  tally (fun e => K (F e)) l

def flow (l : List Leg) (K : ℝ → Prop) := side lo l K - side hi l K

def moment (F : Leg → ℝ) (l : List Leg) :=
  (l.map fun e => (e.sign : ℝ) * F e).sum

theorem at_atom (F : Leg → ℝ) (l : List Leg) (x : ℝ) :
    side F l (· = x) = side F l (· ≤ x) - side F l (· < x) := by
  induction l with
  | nil => simp [side, tally]
  | cons a l ih =>
    simp only [side, tally, List.map_cons, List.sum_cons] at ih ⊢
    rcases lt_trichotomy (F a) x with h | h | h
    · rw [if_neg h.ne, if_pos h.le, if_pos h]; omega
    · rw [if_pos h, if_pos h.le, if_neg (not_lt_of_ge h.ge)]; omega
    · rw [if_neg h.ne', if_neg (not_le.mpr h), if_neg (not_lt_of_ge h.le)]; omega

theorem sum_side (F : Leg → ℝ) (l : List Leg) (S : Finset ℝ) (h : ∀ a ∈ l, F a ∈ S) :
    (∑ x ∈ S, (side F l (· = x) : ℝ) * x) = moment F l := by
  induction l with
  | nil => simp [moment, side, tally]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    have hp (x : ℝ) : side F (a :: l) (· = x) =
        (if F a = x then a.sign else 0) + side F l (· = x) := by
      simp [side, tally]
    simp only [hp, Int.cast_add, add_mul, sum_add_distrib, ih hl]
    rw [Finset.sum_eq_single_of_mem (F a) ha]
    · simp [moment]
    · intro x _ hx
      simp [Ne.symm hx]

theorem flat (l : List Leg) (h : ∀ K, Initial K → flow l K = 0) :
    (l.map weight).sum = 0 := by
  have he (x : ℝ) : side lo l (· = x) = side hi l (· = x) := by
    have h₁ := h (· ≤ x) (fun _ _ h' => le_trans h')
    have h₂ := h (· < x) (fun _ _ h' => lt_of_le_of_lt h')
    rw [at_atom, at_atom hi]
    unfold flow at h₁ h₂
    omega
  let S := (l.map lo).toFinset ∪ (l.map hi).toFinset
  have h₁ := sum_side lo l S (fun a ha => mem_union_left _ (by simp [List.mem_map_of_mem ha]))
  have h₂ := sum_side hi l S (fun a ha => mem_union_right _ (by simp [List.mem_map_of_mem ha]))
  have hm : moment lo l = moment hi l := by
    rw [← h₁, ← h₂]
    exact sum_congr rfl (fun x _ => by rw [he x])
  have hh (v : List Leg) : (v.map weight).sum + moment lo v = moment hi v := by
    induction v with
    | nil => simp [moment]
    | cons a v ih =>
      simp only [moment, List.map_cons, List.sum_cons, weight] at ih ⊢
      linarith
  linarith [hh l]

theorem price_sum {l : List Leg} {δ : ℝ} (h : ∀ e ∈ l, proper δ e) :
    ∃ m : ℕ, m ≤ l.length ∧
      (l.map weight).sum = ((l.map sign).sum : ℤ) - δ * m := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨m, hm, he⟩ := ih hl
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, he, weight]
    rcases ha with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · refine ⟨m+1, by omega, ?_⟩
      rw [hs, ht]
      push_cast
      ring
    · exact ⟨m, by omega, by rw [ht]; ring⟩
    · exact ⟨m, by omega, by rw [ht]; ring⟩

end Leg

end GapProfile
end

/-! ### ProfileOrder -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Intervals of lengths 1 or 1-δ whose endpoints avoid the open gap
can be sorted simultaneously by their left and right endpoints. -/

def Safe (δ x y : ℝ) := y - x ≤ 1 - δ ∨ 1 ≤ y - x

namespace Leg
variable {l : List Leg} {δ : ℝ}

def parallel (l : List Leg) := l.Pairwise fun e f => e.lo ≤ f.lo ∧ e.hi ≤ f.hi

theorem no_nesting {a b : Leg}
    (ha : proper δ a) (hb : proper δ b) (hs : Safe δ a.lo b.hi) (hp : 0 ≤ δ)
    (h : a.lo < b.lo) : a.hi ≤ b.hi := by
  have hu : a.hi - a.lo ≤ 1 := by rcases ha with h | h | h <;> linarith [h.2]
  have hl : 1 - δ ≤ b.hi - b.lo := by rcases hb with h | h | h <;> linarith [h.2]
  rcases hs with ht | ht <;> linarith

theorem order_exists (hp : 0 ≤ δ) (ha : ∀ e ∈ l, proper δ e)
    (hs : ∀ e ∈ l, ∀ f ∈ l, Safe δ e.lo f.hi) :
    ∃ v, v.Perm l ∧ parallel v := by
  let le (a b : Leg) := decide (a.lo + a.hi ≤ b.lo + b.hi)
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hu : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have horder (v : List Leg) (hv : ∀ e ∈ v, e ∈ l)
      (h : v.Pairwise fun a b => le a b = true) : parallel v := by
    induction v with
    | nil => exact List.Pairwise.nil
    | cons a v ih =>
      obtain ⟨ha', hv'⟩ := List.forall_mem_cons.mp hv
      obtain ⟨hs', ht'⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_, ih hv' ht'⟩
      intro b hb
      have hb' := hv' _ hb
      have hw := of_decide_eq_true (hs' b hb)
      change a.lo + a.hi ≤ b.lo + b.hi at hw
      constructor
      · by_contra! hn
        linarith [no_nesting (ha _ hb') (ha _ ha') (hs _ hb' _ ha') hp hn]
      · by_contra! hn
        have hlt : a.lo < b.lo := by linarith
        exact not_lt_of_ge (no_nesting (ha _ ha') (ha _ hb') (hs _ ha' _ hb') hp hlt) hn
  have hperm := l.mergeSort_perm le
  exact ⟨_, hperm, horder _ (fun _ => hperm.mem_iff.mp) (List.pairwise_mergeSort ht hu l)⟩

theorem side_perm {v : List Leg} (p : v.Perm l) (F : Leg → ℝ) (K : ℝ → Prop) :
    side F v K = side F l K := (p.map _).sum_eq

theorem slice_cross (j : ℤ) (ho : parallel l) (h : ∀ e ∈ l, proper δ e)
    (K : ℝ → Prop) (hk : Initial K) :
    flow (slice j l) K = gate j (side lo l K) - gate j (side hi l K) := by
  unfold flow side
  have h₁ := through (f := fun e => K e.lo) j h (ho.imp fun he => hk he.1)
  have h₂ := through (f := fun e => K e.hi) j h (ho.imp fun he => hk he.2)
  rw [h₁, h₂]
  omega

theorem unit_clip (hp : 0 ≤ δ) (ha : ∀ e ∈ l, proper δ e)
    (hs : ∀ e ∈ l, ∀ f ∈ l, Safe δ e.lo f.hi)
    (j : ℤ) (hj : 0 < j) (hl : j ≤ (l.map sign).sum)
    (h : ∀ K, Initial K → gate j (side lo l K) = gate j (side hi l K)) :
    ∃ m : ℕ, m ≤ l.length ∧ δ * m = 1 := by
  obtain ⟨v, hv, ho⟩ := order_exists hp ha hs
  have ht : ∀ e ∈ v, proper δ e := fun e he => ha e (hv.mem_iff.mp he)
  have hu := flat (slice j v) (by
    intro K hk
    rw [slice_cross j ho ht K hk, side_perm hv, side_perm hv, h K hk, sub_self])
  have hg := through (f := fun _ => True) j ht (ho.imp fun _ => id)
  simp only [tally, if_true, (hv.map sign).sum_eq, gate, if_pos hl,
    if_neg (not_le.mpr hj), sub_zero] at hg
  obtain ⟨m, hm, hm'⟩ := price_sum (δ := δ)
    (fun e he => ht e ((slice_bound j v).2 _ he))
  refine ⟨m, hm.trans ((slice_bound j v).1.trans_eq hv.length_eq), ?_⟩
  rw [hu, hg, Int.cast_one] at hm'
  linarith

end Leg

end GapProfile
end

/-! ### ProfilePassage -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Consecutive endpoint values. At most one positive level can
survive slicing. Closed walks have no surviving level. -/

def Spread (δ : ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Safe δ x y

def NextValue (S : Set ℝ) (x y : ℝ) : Prop := ∀ z ∈ S, z ≤ x ∨ y ≤ z

def Reciprocal (d : ℕ) (δ : ℝ) : Prop := ∃ m : ℕ, m ≤ d ∧ δ * m = 1

namespace Leg

structure Passage (l : List Leg) (δ : ℝ) (S : Set ℝ) (x y : ℝ) : Prop where
  good : ∀ e ∈ l, proper δ e
  src : ∀ e ∈ l, e.lo ∈ S
  dst : ∀ e ∈ l, e.hi ∈ S
  count : ∀ K : ℝ → Prop, flow l K = (if K x then 1 else 0) - (if K y then 1 else 0)

variable {l : List Leg} {δ x y : ℝ} {S : Set ℝ}

theorem Passage.bounds (h : Passage l δ S x y) (hs : Spread δ S) :
    ∀ e ∈ l, ∀ f ∈ l, Safe δ e.lo f.hi :=
  fun e he f hf => hs _ (h.src e he) _ (h.dst f hf)

theorem Passage.closed (h : Passage l δ S x x) (hp : 0 ≤ δ)
    (hs : Spread δ S) (hu : 1 ≤ (l.map sign).sum) :
    Reciprocal l.length δ := by
  refine unit_clip hp h.good (h.bounds hs) 1 (by decide) hu ?_
  intro K _
  have he := h.count K
  rw [flow, sub_self, sub_eq_zero] at he
  rw [he]

theorem Passage.neighbours (h : Passage l δ S x y) (hp : 0 ≤ δ)
    (hs : Spread δ S) (hxy : NextValue S x y) (hup : x ≤ y)
    (hn : 2 ≤ (l.map sign).sum) :
    Reciprocal l.length δ := by
  let m := side lo l (· ≤ x)
  obtain ⟨j, hj, hu, hne⟩ : ∃ j : ℤ, 0 < j ∧ j ≤ 2 ∧ j ≠ m := by
    by_cases h' : m = 1
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  refine unit_clip hp h.good (h.bounds hs) j hj (hu.trans hn) ?_
  intro K hk
  have hc := h.count K
  by_cases he : K x ∧ ¬ K y
  · have hm : side lo l K = m := by
      unfold m side tally
      congr 1
      apply List.map_congr_left
      intro a ha
      have he' : K a.lo ↔ a.lo ≤ x := by
        refine ⟨fun ht => ?_, fun ht => hk ht he.1⟩
        exact (hxy _ (h.src _ ha)).resolve_right (fun hy => he.2 (hk hy ht))
      simp only [he']
    rw [flow, if_pos he.1, if_neg he.2] at hc
    unfold gate
    split <;> split <;> omega
  have he' : K x ↔ K y := ⟨fun hx => by_contra fun hy => he ⟨hx, hy⟩, hk hup⟩
  rw [flow, if_congr he' rfl rfl, sub_self, sub_eq_zero] at hc
  rw [hc]

end Leg

end GapProfile
end

/-! ### ProfileWord -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! On a tight walk a positive step is 1 - δ and a negative step is
-1. The following definitions do not depend on an ordering of the
ambient set of potential values. -/

abbrev Word := List Bool

def forward (w : Word) := w.count true

def net (w : Word) : ℤ := 2 * forward w - (w.length : ℤ)

def total (δ : ℝ) (w : Word) := (net w : ℝ) - δ * forward w

def step (δ : ℝ) (e : Bool) : ℝ := if e then 1 - δ else -1

variable {δ x y z : ℝ} {S : Set ℝ} {u v w : Word} {e : Bool}

theorem forward_append (u v : Word) :
    forward (u ++ v) = forward u + forward v := List.count_append

theorem net_append (u v : Word) : net (u ++ v) = net u + net v := by
  simp only [net, forward_append, List.length_append, Nat.cast_add]
  ring

theorem total_append (δ : ℝ) (u v : Word) :
    total δ (u ++ v) = total δ u + total δ v := by
  simp only [total, net_append, forward_append, Nat.cast_add, Int.cast_add]
  ring

theorem total_cons (δ : ℝ) (e : Bool) (w : Word) :
    total δ (e :: w) = step δ e + total δ w := by
  rw [← List.singleton_append, total_append]
  cases e <;> simp [step, total, net, forward]

structure Route (δ : ℝ) (S : Set ℝ) (x y : ℝ) (w : Word) : Prop where
  finish : x + total δ w = y
  stays : ∀ u v : Word, u ++ v = w → x + total δ u ∈ S

theorem Route.start (h : Route δ S x y w) : x ∈ S := by
  simpa [total, net, forward] using h.stays [] w rfl

theorem Route.stop (h : Route δ S x y w) : y ∈ S := by
  rw [← h.finish]
  exact h.stays w [] (List.append_nil _)

theorem Route.nil (hx : x ∈ S) : Route δ S x x [] := by
  constructor
  · simp [total, net, forward]
  intro u v h
  obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp h
  simpa [total, net, forward] using hx

theorem Route.cons (h : Route δ S y z w) (hx : x ∈ S) (he : x + step δ e = y) :
    Route δ S x z (e :: w) := by
  constructor
  · rw [total_cons, ← add_assoc, he, h.finish]
  rintro (_ | ⟨a, t⟩) v ht
  · simpa [total, net, forward] using hx
  obtain ⟨rfl, ht'⟩ := List.cons.inj ht
  rw [total_cons, ← add_assoc, he]
  exact h.stays t v ht'

theorem Route.rest (h : Route δ S x y (e :: w)) :
    Route δ S (x + step δ e) y w := by
  constructor
  · rw [add_assoc, ← total_cons, h.finish]
  intro t v ht
  rw [add_assoc, ← total_cons]
  exact h.stays _ _ (congrArg (List.cons e) ht)

theorem Route.head (h : Route δ S x y (u ++ v)) :
    Route δ S x (x + total δ u) u :=
  ⟨rfl, fun a b ha => h.stays a (b ++ v) (by rw [← List.append_assoc, ha])⟩

theorem Route.tail (h : Route δ S x y (u ++ v)) :
    Route δ S (x + total δ u) y v := by
  constructor
  · rw [add_assoc, ← total_append, h.finish]
  intro a b ha
  rw [add_assoc, ← total_append]
  exact h.stays (u ++ a) b (by rw [List.append_assoc, ha])

theorem Route.segment (h : Route δ S x y w) (i : ℕ) : x + total δ (w.take i) ∈ S :=
  h.stays _ _ (List.take_append_drop i w)

end GapProfile
end

/-! ### ProfileConnect -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! From displacement constraints to the clipping identity. -/

open Leg
variable {δ x y z : ℝ} {S : Set ℝ} {w : Word}

theorem prepend_leg (a : Leg) (l : List Leg) (K : ℝ → Prop) :
    flow (a::l) K =
      (if K a.lo then a.sign else 0) - (if K a.hi then a.sign else 0) + flow l K := by
  simp only [flow, side, tally, List.map_cons, List.sum_cons]
  omega

theorem Route.intervals (h : Route δ S x y w) :
    ∃ l : List Leg, Passage l δ S x y ∧ l.length = w.length ∧
      (l.map sign).sum = net w := by
  induction w generalizing x with
  | nil =>
    have he : x = y := by simpa [total, net, forward] using h.finish
    subst y
    exact ⟨[], ⟨by simp, by simp, by simp, fun K => by simp [flow, side, tally]⟩,
      rfl, by simp [net, forward]⟩
  | cons e w ih =>
    obtain ⟨l, hl, hn, hs⟩ := ih h.rest
    have hx := h.start
    have hz := h.rest.start
    cases e
    · refine ⟨⟨x + step δ false, x, -1⟩ :: l, ?_, by simp [hn], ?_⟩
      · refine ⟨List.forall_mem_cons.mpr ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), hl.good⟩,
          List.forall_mem_cons.mpr ⟨hz, hl.src⟩,
          List.forall_mem_cons.mpr ⟨hx, hl.dst⟩, ?_⟩
        · simp [step]
        intro K
        rw [prepend_leg, hl.count]
        dsimp only
        split_ifs <;> omega
      rw [List.map_cons, List.sum_cons, hs]
      simp [net, forward]
      omega
    · refine ⟨⟨x, x + step δ true, 1⟩ :: l, ?_, by simp [hn], ?_⟩
      · refine ⟨List.forall_mem_cons.mpr ⟨Or.inl ⟨rfl, ?_⟩, hl.good⟩,
          List.forall_mem_cons.mpr ⟨hx, hl.src⟩,
          List.forall_mem_cons.mpr ⟨hz, hl.dst⟩, ?_⟩
        · simp [step]
        intro K
        rw [prepend_leg, hl.count]
        dsimp only
        omega
      rw [List.map_cons, List.sum_cons, hs]
      simp [net, forward]
      omega

theorem Reciprocal.more {d n : ℕ} (h : Reciprocal d δ) (hle : d ≤ n) :
    Reciprocal n δ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m, hm.trans hle, he⟩

theorem close_or_unit (h : Route δ S x x w) (hp : 0 < δ) (hs : Spread δ S)
    (hn : 0 < forward w) : Reciprocal w.length δ := by
  obtain ⟨l, hl, he, hw⟩ := h.intervals
  rw [← he]
  apply hl.closed hp.le hs
  have hm : 0 < (net w : ℝ) := by
    have hh := h.finish
    unfold total at hh
    have : (0 : ℝ) < forward w := by exact_mod_cast hn
    linarith [mul_pos hp this]
  have hh : 0 < net w := by exact_mod_cast hm
  omega

theorem single_turn (h : Route δ S x y w) (hp : 0 < δ) (hs : Spread δ S)
    (hx : x < y) (hn : NextValue S x y) :
    net w = 1 ∨ Reciprocal w.length δ := by
  obtain ⟨l, hl, he, hw⟩ := h.intervals
  have hm : 0 < (net w : ℝ) := by
    have hh := h.finish
    unfold total at hh
    linarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (forward w))]
  have hh : 0 < net w := by exact_mod_cast hm
  by_cases ht : net w = 1
  · exact Or.inl ht
  refine Or.inr ?_
  rw [← he]
  exact hl.neighbours hp.le hs hn hx.le (by omega)

end GapProfile
end
