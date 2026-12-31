import LocalTest.Geometry

/-! # Information and entropy at variable stopping depths -/

noncomputable section
open Finset Real
namespace LocalTest

section Pay

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable (c : Rates) {P V F : Finset X} {U : Finset (Finset X)} {e : ℝ}

open scoped Classical in
def allowance (P F V : Finset X) :=
  if V = F then T.mass P - T.mass V else c.ordinary * T.mass V

open scoped Classical in
def nodeWeight (P V : Finset X) := if V = P then 0 else T.mass P

theorem allowance_nn (F : Finset X) (hv : V.Nonempty) (h : V ⊆ P) :
    0 ≤ T.allowance c P F V := by
  unfold allowance
  split
  · exact sub_nonneg.mpr (T.mass_mono h)
  · exact mul_nonneg c.floor (T.mass_pos hv).le

theorem nodeWeight_nn (hp : P.Nonempty) (V : Finset X) : 0 ≤ T.nodeWeight P V := by
  unfold nodeWeight
  split
  · exact le_rfl
  · exact (T.mass_pos hp).le

theorem jump_price (hv : V.Nonempty) (h : V ⊆ P) (r : Split V U)
    {k : ℝ} (hk : 0 ≤ k)
    (choice : log (T.mass P) - log (T.mass V) ≤ k ∨ k = c.K)
    (count : (U.card : ℝ) ≤ exp (c.A * k))
    (gain : c.b/4 * (T.mass V * k) ≤ (∑ R ∈ U, T.gain P R) + e) :
    T.ticket P V + (∑ R ∈ U, T.ticket V R) ≤
      c.price * ((∑ R ∈ U, T.gain P R) + e) + exp (-c.t) * T.mass P := by
  have ha := T.capped hv h hk c.capacity c.cutoff choice
  have hb := T.refinement_bound hv r count
  have hh := mul_le_mul_of_nonneg_left gain c.price_nn
  have hid : c.price * (c.b/4 * (T.mass V * k)) =
      (c.t / c.K + c.A) * (T.mass V * k) := by
    rw [← mul_assoc, Rates.price, div_mul_cancel₀ _ (ne_of_gt (div_pos c.success (by norm_num)))]
  rw [hid] at hh
  linarith only [ha, hb, hh]

theorem move_price (hv : V.Nonempty) (h : V ⊆ P) (r : Split V U)
    (move : T.Move c P F V U e) :
    T.ticket P V + (∑ R ∈ U, T.ticket V R) ≤
      T.allowance c P F V + c.price * ((∑ R ∈ U, T.gain P R) + e) +
        exp (-c.t) * T.nodeWeight P V := by
  cases move with
  | stay one zero simple =>
    subst U e
    have cost : T.ticket P V ≤ T.allowance c P F V := by
      unfold allowance
      split
      · exact T.largest hv h
      · rename_i he
        rw [mul_comm c.ordinary]
        exact mul_le_mul_of_nonneg_left (simple.resolve_left he) (T.mass_pos hv).le
    rw [sum_singleton, sum_singleton, add_zero,
      show T.ticket V V = 0 by simp [ticket], add_zero]
    exact (cost.trans (le_add_of_nonneg_right (mul_nonneg c.price_nn (T.gain_nn hv h)))).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (T.nodeWeight_nn (hv.mono h) V)))
  | jump proper k δ hk hδ cover count small bad inside tests debit =>
    subst e
    rw [nodeWeight, if_neg proper]
    have g := T.rare hv h r hk hδ small bad inside tests
    have a := T.jump_price c hv h r hk cover count g
    linarith only [a, T.allowance_nn c F hv h]

end Table

end Pay

section Node

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable (c : Rates) {P V F : Finset X} {U : Finset (Finset X)} {e : ℝ}

theorem total_allowance (h : Split P U) (hf : F ∈ U) :
    ∑ V ∈ U, T.allowance c P F V = (1+c.ordinary) * (T.mass P - T.mass F) := by
  classical
  have he (V : Finset X) : T.allowance c P F V =
      (if V = F then T.mass P - T.mass F - c.ordinary * T.mass F else 0) +
        c.ordinary * T.mass V := by
    by_cases hv : V = F
    · subst V
      simp [allowance]
    · simp [allowance, hv]
  simp only [he, sum_add_distrib, ← mul_sum, T.mass_sum h]
  rw [sum_ite_eq', if_pos hf]
  ring

def potential (P : Finset X) := T.H P - c.price * T.I P

theorem amortized (hv : V.Nonempty) (h : V ⊆ P) (r : Split V U)
    (move : T.Move c P F V U e) :
    T.ticket P V + (∑ R ∈ U, (T.ticket V R + T.H R)) -
      c.price * (∑ R ∈ U, (T.gain P R + T.I R)) ≤
    T.allowance c P F V + c.price * e + exp (-c.t) * T.nodeWeight P V +
      ∑ R ∈ U, T.potential c R := by
  simp only [potential, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [T.move_price c hv h r move]

theorem node (d : T.Decision c P) :
    T.potential c P ≤ (1+c.ordinary) * (T.mass P - T.mass d.leader) +
      c.price * (∑ V ∈ d.first, d.error V) +
      exp (-c.t) * (∑ V ∈ d.first, T.nodeWeight P V) +
      ∑ V ∈ d.first, ∑ R ∈ d.cells V, T.potential c R := by
  have h := sum_le_sum (s := d.first) fun V hV =>
    T.amortized c (d.initial.ne V hV) (d.initial.sub V hV) (d.next V hV) (d.action V hV)
  rw [sum_sub_distrib, ← mul_sum, T.jump_entropy d.initial d.next,
    T.jump_information d.initial d.next] at h
  conv_rhs at h =>
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, T.total_allowance c d.initial d.member]
  exact h

theorem silent_level (h : U = {P}) : ∑ V ∈ U, T.nodeWeight P V = 0 := by
  simp [h, nodeWeight]

end Table

end Node

section Tree

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable (c : Rates)

/-- Each decision selects its next cells separately in each first
child. The three totals are missed leader mass, weighted boundary
pairs, and weight of genuine branch entries. -/
inductive Run : Finset X → ℝ → ℝ → ℝ → Prop
  | leaf (x : X) : Run {x} 0 0 0
  | visit {P : Finset X} (d : T.Decision c P)
      (miss close active : Finset X → Finset X → ℝ)
      (continueAt : ∀ V ∈ d.first, ∀ R ∈ d.cells V,
        Run R (miss V R) (close V R) (active V R)) :
      Run P
        ((T.mass P - T.mass d.leader) + ∑ V ∈ d.first, ∑ R ∈ d.cells V, miss V R)
        ((∑ V ∈ d.first, d.error V) + ∑ V ∈ d.first, ∑ R ∈ d.cells V, close V R)
        ((∑ V ∈ d.first, T.nodeWeight P V) + ∑ V ∈ d.first, ∑ R ∈ d.cells V, active V R)

theorem tree {P : Finset X} {miss close active : ℝ}
    (h : T.Run c P miss close active) :
    T.potential c P ≤ (1+c.ordinary) * miss + c.price * close + exp (-c.t) * active := by
  induction h with
  | leaf x =>
    obtain ⟨hh, hi⟩ := T.terminal x
    simp [potential, hh, hi]
  | visit d a f g _ ih =>
    have hs := sum_le_sum (s := d.first) fun V hV =>
      sum_le_sum (s := d.cells V) fun R hR => ih V hV R hR
    refine (T.node c d).trans ?_
    simp only [sum_add_distrib, ← mul_sum] at hs
    linarith only [hs]

theorem entropy_tree {P : Finset X} {miss close active : ℝ}
    (h : T.Run c P miss close active) :
    T.H P ≤ c.price * (T.I P + close) + (1+c.ordinary) * miss + exp (-c.t) * active := by
  have ht := T.tree c h
  unfold potential at ht
  linarith only [ht]

end Table

end Tree

section Budget

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (L : Levels X) (c : Rates) (Z : ℕ → Finset X → ℝ)
    {j : ℕ} {P : Finset X}

/-- A decision valid in a fixed ordinary tree. Each first child
has its own number of extra levels. The available amount Z is
compared to ordinary children before any levels are skipped. -/
structure Backed (j : ℕ) (P : Finset X) where
  step : T.Decision c P
  first : step.first = L.front j 1 P
  extra : Finset X → ℕ
  targets : ∀ V ∈ step.first, step.cells V = L.front (j+1) (extra V) V
  nonnegative : ∀ V ∈ step.first, 0 ≤ step.error V
  paid : (1+c.ordinary) * (T.mass P - T.mass step.leader) +
      c.price * (∑ V ∈ step.first, step.error V) +
      exp (-c.t) * (∑ V ∈ step.first, T.nodeWeight P V) +
      ∑ V ∈ step.first, Z (j+1) V ≤ Z j P

def covered (P : Finset X) (a : ℝ) : Prop :=
  ∃ m e u, T.Run c P m e u ∧
    (1+c.ordinary) * m + c.price * e + exp (-c.t) * u ≤ a

theorem monotone (all : ∀ ⦃i Q⦄, L.node i Q → Nonempty (T.Backed L c Z i Q))
    (h : L.node j P) : ∑ V ∈ L.front j 1 P, Z (j+1) V ≤ Z j P := by
  obtain ⟨d⟩ := all h
  rw [← d.first]
  have hh := sub_nonneg.mpr (T.mass_mono (d.step.initial.sub _ d.step.member))
  have h1 := mul_nonneg (add_nonneg zero_le_one c.floor) hh
  have h2 := mul_nonneg c.price_nn (sum_nonneg d.nonnegative)
  have h3 := mul_nonneg (exp_pos (-c.t)).le (sum_nonneg (s := d.step.first)
    (fun V _ => T.nodeWeight_nn (L.pos h) V))
  exact le_trans (le_add_of_nonneg_left (add_nonneg (add_nonneg h1 h2) h3)) d.paid

theorem Backed.descend {T : Table X Y} {L : Levels X} {c : Rates}
    {Z : ℕ → Finset X → ℝ} (d : T.Backed L c Z j P)
    (h : L.node j P) (V : Finset X) (hv : V ∈ d.step.first)
    (R : Finset X) (hr : R ∈ d.step.cells V) :
    L.node (j+1+d.extra V) R := by
  rw [d.targets V hv] at hr
  rw [d.first] at hv
  exact L.child (L.child h 1 V hv) (d.extra V) R hr

end Table

end Budget

section Descend

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (L : Levels X) (c : Rates) (Z : ℕ → Finset X → ℝ)
    {j : ℕ} {P : Finset X}

theorem extend_covered
    (all : ∀ ⦃i Q⦄, L.node i Q → Nonempty (T.Backed L c Z i Q))
    (h : L.node j P) (d : T.Backed L c Z j P)
    (kids : ∀ V ∈ d.step.first, ∀ R ∈ d.step.cells V,
      T.covered c R (Z (j+1+d.extra V) R)) : T.covered c P (Z j P) := by
  classical
  have pick (V R : Finset X) : ∃ m e u : ℝ, V ∈ d.step.first → R ∈ d.step.cells V →
      T.Run c R m e u ∧ (1+c.ordinary) * m + c.price * e +
        exp (-c.t) * u ≤ Z (j+1+d.extra V) R := by
    by_cases hh : V ∈ d.step.first ∧ R ∈ d.step.cells V
    · obtain ⟨m,e,u,hr⟩ := kids V hh.1 R hh.2
      exact ⟨m,e,u,fun _ _ => hr⟩
    · exact ⟨0,0,0,fun hv hr => (hh ⟨hv,hr⟩).elim⟩
  choose m e u spec using pick
  refine ⟨_, _, _, Run.visit d.step m e u (fun V hv R hr => (spec V R hv hr).1), ?_⟩
  have le (V) (hv : V ∈ d.step.first) :
      ∑ R ∈ d.step.cells V, ((1+c.ordinary) * m V R + c.price * e V R +
        exp (-c.t) * u V R) ≤ Z (j+1) V := by
    refine (sum_le_sum fun R hr => (spec V R hv hr).2).trans ?_
    rw [d.targets V hv]
    have hc := L.child h 1 V (d.first ▸ hv)
    exact L.later (Z := Z) (fun {_ _} h0 => T.monotone L c Z all h0) hc (d.extra V)
  have ht := sum_le_sum le
  simp only [sum_add_distrib, ← mul_sum] at ht
  linarith only [ht, d.paid]

theorem construct
    (all : ∀ ⦃i Q⦄, L.node i Q → Nonempty (T.Backed L c Z i Q))
    (endpoints : ∀ ⦃i Q⦄, L.node i Q → L.depth ≤ i → 0 ≤ Z i Q)
    (h : L.node j P) : T.covered c P (Z j P) := by
  suffices hs : ∀ n : ℕ, L.depth ≤ j+n → T.covered c P (Z j P) from
    hs L.depth (by omega)
  intro n
  induction n generalizing j P with
  | zero =>
    intro hn
    obtain ⟨x,rfl⟩ := L.terminal h hn
    exact ⟨0,0,0, Run.leaf x, by simpa using endpoints h hn⟩
  | succ n ih =>
    intro hn
    obtain ⟨d⟩ := all h
    refine T.extend_covered L c Z all h d ?_
    intro V hv R hr
    exact ih (d.descend h V hv R hr) (by omega)

theorem potential_le
    (all : ∀ ⦃i Q⦄, L.node i Q → Nonempty (T.Backed L c Z i Q))
    (endpoints : ∀ ⦃i Q⦄, L.node i Q → L.depth ≤ i → 0 ≤ Z i Q)
    (h : L.node j P) : T.potential c P ≤ Z j P := by
  obtain ⟨m,e,u,run,hle⟩ := T.construct L c Z all endpoints h
  exact (T.tree c run).trans hle

end Table

end Descend

end LocalTest
end
