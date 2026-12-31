import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin

/-! ### SharpWalk -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Walks in a complete graph. The terminal vertex is supplied separately. -/

variable {V T : Type}

def run [AddMonoid T] (f : V → V → T) : List V → V → T
  | [], _ => 0
  | a :: l, b => f a (l.headD b) + run f l b

theorem head_cat (s t : List V) (b : V) :
    (s ++ t).headD b = s.headD (t.headD b) := by
  cases s <;> rfl

theorem run_cat [AddMonoid T] (f : V → V → T) (s t : List V) (b : V) :
    run f (s ++ t) b = run f s (t.headD b) + run f t b := by
  induction s with
  | nil => simp [run]
  | cons a l ih => simp [run, ih, add_assoc]

def paths (x y : V) : Set (List V) := {l | l.Nodup ∧ l.headD y = x}

variable [Fintype V]

private theorem bounded (n : ℕ) :
    {l : List V | l.length ≤ n}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton []).subset (by intro l h; simpa using h)
  | succ n ih =>
    refine ((Set.finite_singleton []).union
      (Set.Finite.image2 List.cons Set.finite_univ ih)).subset ?_
    rintro (_ | ⟨a, l⟩) h
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Set.mem_univ _, l, by simpa using h, rfl⟩

theorem finite_paths (x y : V) : (paths x y).Finite :=
  (bounded (Fintype.card V)).subset fun _ h => h.1.length_le_card

def NoDebt (f : V → V → ℝ) : Prop :=
  ∀ (l : List V) (y : V), l.Nodup → l.headD y = y → 0 ≤ run f l y

variable {f : V → V → ℝ}

theorem shortest (hd : NoDebt f) (x y : V) :
    ∃ l ∈ paths x y, y ∉ l ∧ ∀ t ∈ paths x y, run f l y ≤ run f t y := by
  let s := finite_paths x y
  have ne : s.toFinset.Nonempty :=
    ⟨[x], s.mem_toFinset.mpr ⟨by simp, rfl⟩⟩
  obtain ⟨l, hl, hl'⟩ := Finset.exists_min_image s.toFinset (fun t => run f t y) ne
  have hm := s.mem_toFinset.mp hl
  have hb : ∀ t ∈ paths x y, run f l y ≤ run f t y :=
    fun t ht => hl' t (s.mem_toFinset.mpr ht)
  by_cases hy : y ∈ l
  · obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hy
    obtain ⟨ha, htail, hab⟩ := List.nodup_append.mp hm.1
    refine ⟨a, ⟨ha, ?_⟩, fun h => hab y h y (by simp) rfl, fun t ht => ?_⟩
    · simpa [head_cat] using hm.2
    · have hp := hd (y :: b) y htail rfl
      have h := hb t ht
      rw [run_cat, List.headD_cons] at h
      exact (le_add_of_nonneg_right hp).trans h
  · exact ⟨l, hm, hy, hb⟩

def Feasible (f : V → V → ℝ) (p : V → ℝ) : Prop :=
  ∀ a b, p b ≤ p a + f a b

def Tight (f : V → V → ℝ) (p : V → ℝ) (x y : V) : Prop :=
  ∃ l ∈ paths x y, y ∉ l ∧ p y = run f l y

theorem potential (hd : NoDebt f) (x : V) :
    ∃ p, p x = 0 ∧ Feasible f p ∧ ∀ y, Tight f p x y := by
  choose l hl hfree hm using shortest hd x
  let p := fun y => run f (l y) y
  refine ⟨p, ?_, ?_, fun y => ⟨l y, hl y, hfree y, rfl⟩⟩
  · apply le_antisymm
    · exact hm x [] ⟨by simp, rfl⟩
    · exact hd (l x) x (hl x).1 (hl x).2
  · intro a b
    have he : l a ++ [a] ∈ paths x b := by
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append_comm]
        exact List.nodup_cons.mpr ⟨hfree a, (hl a).1⟩
      · simpa [head_cat] using (hl a).2
    have h := hm b _ he
    simpa [run_cat, run, p] using h

omit [Fintype V] in
theorem Feasible.travel {p : V → ℝ} (hp : Feasible f p) (l : List V) (y : V) :
    p y ≤ p (l.headD y) + run f l y := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    rw [run, List.headD_cons, ← add_assoc]
    exact ih.trans (add_le_add_left (hp a (l.headD y)) _)

end SharpProbe
end

/-! ### SharpFee -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Integer edge lengths and marked forward steps.
A marked step has length one before the discount. -/

variable {V : Type} (z : V → ℝ) (δ : ℝ)

def toll (a b : V) : ℤ := max (-1) ⌈z b - z a⌉

def mark (a b : V) : ℕ := if 0 < z b - z a ∧ z b - z a < 1 then 1 else 0

def fee (a b : V) : ℝ := toll z a b - δ * mark z a b

theorem short_up {a b : V} (hp : 0 < z b - z a) (hu : z b - z a < 1) :
    toll z a b = 1 ∧ mark z a b = 1 := by
  have h : ⌈z b - z a⌉ = 1 := Int.ceil_eq_iff.mpr (by simpa using And.intro hp hu.le)
  simp [toll, h, mark, hp, hu]

theorem edge_info (a b : V) :
    mark z a b ≤ 1 ∧ 2 * (mark z a b : ℤ) - 1 ≤ toll z a b ∧
    z b - z a ≤ (toll z a b : ℝ) ∧
    (0 < mark z a b → z b - z a < (toll z a b : ℝ)) := by
  by_cases h : 0 < z b - z a ∧ z b - z a < 1
  · obtain ⟨ht, hm⟩ := short_up z h.1 h.2
    rw [hm, ht]
    norm_num
    constructor <;> linarith [h.2]
  · have ht : -1 ≤ toll z a b := le_max_left _ _
    have hu : ⌈z b - z a⌉ ≤ toll z a b := le_max_right _ _
    have hr := (Int.le_ceil (z b - z a)).trans (Int.cast_le.mpr hu)
    have he : mark z a b = 0 := if_neg h
    rw [he]
    refine ⟨by decide, by omega, hr, by simp⟩

theorem walk_info (l : List V) (y : V) :
    run (T := ℕ) (mark z) l y ≤ l.length ∧
    2 * (run (T := ℕ) (mark z) l y : ℤ) - l.length ≤ run (T := ℤ) (toll z) l y ∧
    z y - z (l.headD y) ≤ (run (T := ℤ) (toll z) l y : ℝ) ∧
    (0 < run (T := ℕ) (mark z) l y → z y - z (l.headD y) < (run (T := ℤ) (toll z) l y : ℝ)) := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := edge_info z a (l.headD y)
    obtain ⟨g₁, g₂, g₃, g₄⟩ := ih
    simp only [run, List.length_cons, List.headD_cons, Int.cast_add]
    refine ⟨by omega, by omega, by linarith, ?_⟩
    intro hm
    rcases Nat.eq_zero_or_pos (mark z a (l.headD y)) with he | he
    · have hp := g₄ (by omega)
      linarith
    · have hp := h₄ he
      linarith

theorem charge (l : List V) (y : V) :
    run (fee z δ) l y = (run (T := ℤ) (toll z) l y : ℝ) - δ * run (T := ℕ) (mark z) l y := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run, ih, fee, Int.cast_add, Nat.cast_add]
    ring

theorem walk_floor (hδ : δ ≤ 1) (l : List V) (y : V) :
    (run (T := ℕ) (mark z) l y : ℝ) - l.length ≤ run (fee z δ) l y := by
  rw [charge]
  obtain ⟨_, h, _⟩ := walk_info z l y
  have he : 2 * (run (T := ℕ) (mark z) l y : ℝ) - l.length ≤ (run (T := ℤ) (toll z) l y : ℝ) := by
    exact_mod_cast h
  nlinarith [show (0 : ℝ) ≤ run (T := ℕ) (mark z) l y by positivity]

end SharpProbe
end

/-! ### SharpCycles -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The flag-only bound uses an integer count of at most ⌈d/2⌉
marked steps per unit of the gross cost of a closed walk. -/

variable {d K : ℕ} {δ : ℝ}

theorem cycle_arithmetic {m : ℕ} {t : ℤ} (hδ : 0 ≤ δ) (hK : 1 ≤ K)
    (hb : (K : ℝ) * δ ≤ 1) (ht : 1 ≤ t)
    (hc : 2 * (m : ℤ) - 2 * K ≤ t) :
    δ * m ≤ (t : ℝ) := by
  have hs : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hl : δ ≤ 1 := by nlinarith
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rcases le_or_gt m K with h | h
  · have he : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
    nlinarith
  · have he : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show K + 1 ≤ m from h)
    have hh : 2 * (m : ℝ) - 2 * K ≤ (t : ℝ) := by exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (m : ℝ) - K by linarith)]


theorem no_debt (z : Fin d → ℝ) (hδ : 0 ≤ δ) (hK : 1 ≤ K) (hcard : d ≤ 2 * K)
    (hb : (K : ℝ) * δ ≤ 1) : NoDebt (fee z δ) := by
  intro l y hnd hloop
  obtain ⟨_, h, hn, hs⟩ := walk_info z l y
  rw [hloop, sub_self] at hn hs
  rw [charge, sub_nonneg]
  rcases Nat.eq_zero_or_pos (run (T := ℕ) (mark z) l y) with he | he
  · simpa [he] using hn
  · have ht : (0 : ℤ) < run (T := ℤ) (toll z) l y := by exact_mod_cast hs he
    have hl : l.length ≤ d := by simpa using hnd.length_le_card
    exact cycle_arithmetic hδ hK hb (by omega) (by omega)

theorem solved (z : Fin d → ℝ) (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (hb : ((d : ℝ) - 1) * δ ≤ 1) (x : Fin d) :
    ∃ p, p x = 0 ∧ Feasible (fee z δ) p ∧ ∀ y, Tight (fee z δ) p x y := by
  apply potential
  apply no_debt (K := d - 1) z hδ (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  exact hb

end SharpProbe
end

/-! ### SharpPrefix -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The smallest vertex visited by a simple path controls the possible
negative displacement to the left of its source. -/

variable {d : ℕ} {z p : Fin d → ℝ} {δ : ℝ}

theorem early {l : List (Fin d)} {y : Fin d} (hl : l.Nodup) (hy : y ∉ l) :
    ∃ w ∈ y :: l, w.val + l.length < d := by
  have hn := List.nodup_cons.mpr ⟨hy, hl⟩
  have hc : l.length + 1 ≤ d := by simpa using hn.length_le_card
  by_contra! h
  let a : Fin d := ⟨d - l.length, by
    have := h y (by simp)
    omega⟩
  have hsub : (y :: l).toFinset ⊆ Finset.Ici a := by
    intro w hw
    have he := h w (by simpa using hw)
    apply Finset.mem_Ici.mpr
    change d - l.length ≤ w.val
    omega
  have he := Finset.card_le_card hsub
  rw [Fin.card_Ici, List.toFinset_card_of_nodup hn, List.length_cons] at he
  dsimp [a] at he
  omega

theorem along {l : List (Fin d)} {y w : Fin d}
    (hp : Feasible (fee z δ) p) (hδ : δ ≤ 1)
    (h : p y = run (fee z δ) l y)
    (hw : w ∈ y :: l) :
    (run (T := ℕ) (mark z) l y : ℝ) - l.length ≤ p w := by
  rcases List.mem_cons.mp hw with rfl | hw
  · rw [h]
    exact walk_floor z δ hδ _ _
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hw
  have hg := hp.travel (w :: b) y
  rw [List.headD_cons] at hg
  rw [run_cat, List.headD_cons] at h
  have hu := walk_floor z δ hδ a w
  have hv := (walk_info z (w :: b) y).1
  have hv' : (run (T := ℕ) (mark z) (w :: b) y : ℝ) ≤ ((w :: b).length : ℝ) := by
    exact_mod_cast hv
  rw [run_cat, List.headD_cons, Nat.cast_add, List.length_append, Nat.cast_add]
  linarith

theorem return_bound {l : List (Fin d)} {y o : Fin d}
    (hp : Feasible (fee z δ) p) (hδ : δ ≤ 1)
    (h : p y = run (fee z δ) l y)
    (hl : l.Nodup) (hy : y ∉ l)
    (ho : ∀ w : Fin d, p w ≤ p o + w.val) :
    -p o ≤ (d : ℝ) - run (T := ℕ) (mark z) l y - 1 := by
  obtain ⟨w, hw, hb⟩ := early hl hy
  have ha := along hp hδ h hw
  have he : (w.val : ℝ) + l.length + 1 ≤ (d : ℝ) := by
    exact_mod_cast (show w.val + l.length + 1 ≤ d from hb)
  linarith [ho w]

end SharpProbe
end

/-! ### SharpMixed -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Simultaneous separation of one point cut and a flag ideal.
The term δ² comes from spending a single marked step and charging its
place on the simple path exactly once. -/

structure Margin (d : ℕ) (δ : ℝ) : Prop where
  dim : 2 ≤ d
  pos : 0 < δ
  half : δ ≤ 1 / 2
  cycle : ((d : ℝ) - 1) * δ ≤ 1
  joint : d * δ ≤ 1 + δ ^ 2

variable {d m : ℕ} {δ U R : ℝ}

theorem Margin.rise (h : Margin d δ) (hm : m < d)
    (ha : 1 - δ * m ≤ U) (hb : 2 * m - (d - 1 : ℝ) - δ * m ≤ U) :
    δ ≤ U := by
  rcases lt_or_eq_of_le (show m + 1 ≤ d from hm) with hlt | he
  · have hs : (m : ℝ) + 2 ≤ d := by
      exact_mod_cast (show m + 2 ≤ d by omega)
    nlinarith [h.pos, h.cycle]
  · have hs : (m : ℝ) + 1 = d := by exact_mod_cast he
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast h.dim
    nlinarith [h.half]

theorem Margin.trade (h : Margin d δ) (ha : 1 - δ * m ≤ U)
    (hr : R ≤ (d : ℝ) - m - 1) (hs : R ≤ (d : ℝ) - 2) :
    δ * R ≤ (1 - δ) * U := by
  have hd := h.pos
  have ht : 0 ≤ 1 - δ := by linarith [h.half]
  have hu := mul_le_mul_of_nonneg_left ha ht
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    rw [Nat.cast_zero] at hu
    nlinarith [h.cycle]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have he := mul_le_mul_of_nonneg_left hm' (sq_nonneg δ)
    linarith [h.joint, mul_le_mul_of_nonneg_left hr hd.le]

theorem joint_bound (h : Margin d δ) {z p : Fin d → ℝ} {x y o : Fin d}
    (hxy : x < y) (hz : StrictMono z)
    (hp : Feasible (fee z δ) p) (hx : p x = 0) (hy : Tight (fee z δ) p x y)
    (ho : ∀ w : Fin d, p w ≤ p o + w.val) :
    δ ≤ p y ∧ δ * (-p o) ≤ (1 - δ) * p y := by
  obtain ⟨l, ⟨hl, hs⟩, hn, he⟩ := hy
  have hk : l.length + 1 ≤ d := by
    simpa using (List.nodup_cons.mpr ⟨hn, hl⟩).length_le_card
  obtain ⟨hm, hg, hu, _⟩ := walk_info z l y
  rw [hs] at hu
  have ht : (0 : ℝ) < run (T := ℤ) (toll z) l y := (sub_pos.mpr (hz hxy)).trans_le hu
  have ht' : (0 : ℤ) < run (T := ℤ) (toll z) l y := by exact_mod_cast ht
  have ht'' : (1 : ℝ) ≤ run (T := ℤ) (toll z) l y := by
    exact_mod_cast (show (1 : ℤ) ≤ run (T := ℤ) (toll z) l y by omega)
  have hf : 2 * (run (T := ℕ) (mark z) l y : ℝ) - l.length ≤ (run (T := ℤ) (toll z) l y : ℝ) := by
    exact_mod_cast hg
  have hk' : (l.length : ℝ) + 1 ≤ d := by exact_mod_cast hk
  have ha : 1 - δ * (run (T := ℕ) (mark z) l y : ℝ) ≤ p y := by
    rw [he, charge]
    linarith
  constructor
  · apply h.rise (m := run (T := ℕ) (mark z) l y) (by omega) ha
    rw [he, charge]
    linarith
  · apply h.trade ha (return_bound hp (by linarith [h.half]) he hl hn ho)
    have hu' : (x.val : ℝ) + 2 ≤ d := by
      exact_mod_cast (show x.val + 2 ≤ d by omega)
    linarith [ho x]

end SharpProbe
end
