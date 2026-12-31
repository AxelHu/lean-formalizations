import LocalTest.Tree

/-! # Constructing every decision and summing costs over the tree -/

noncomputable section
open Finset Real
namespace LocalTest

section Stock

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}


def unitsCost (j : ℕ) (P : Finset X) := ∑ x ∈ P, T.w x * G.units j x

def shellCost (P : Finset X) := ∑ x ∈ P, T.w x * (G.shells x).card

theorem unitsCost_nn (j : ℕ) (P : Finset X) : 0 ≤ T.unitsCost G j P :=
  sum_nonneg fun x _ => mul_nonneg (T.pos x).le (G.units_nonneg _ _)

theorem root_bound (P : Finset X) : T.unitsCost G 0 P ≤ 2 * T.shellCost G P := by
  unfold unitsCost shellCost
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (G.units_bound _) (T.pos x).le

theorem unit_step (h : L.node j P) :
    ∑ V ∈ L.front j 1 P, T.nodeWeight P V +
      p.B * (∑ V ∈ L.front j 1 P, T.unitsCost G (j+1) V) ≤ p.B * T.unitsCost G j P := by
  classical
  unfold unitsCost
  rw [(L.partition h 1).sum]
  by_cases real : L.front j 1 P = {P}
  · rw [T.silent_level real, zero_add]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (G.decrease j x) (T.pos x).le) p.arity
  have hu : ∑ V ∈ L.front j 1 P, T.nodeWeight P V ≤ p.B * T.mass P := by
    have hp := (T.mass_pos (L.pos h)).le
    refine (sum_le_sum (g := fun _ => T.mass P) fun V _ => ?_).trans ?_
    · unfold nodeWeight
      split <;> first | exact hp | exact le_rfl
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (G.thin h) hp
  refine (add_le_add_left hu _).trans ?_
  rw [← mul_add, mass, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) p.arity
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left (G.spend h real hx) (T.pos x).le

end Table

end Stock

section Bank

namespace Precision

def multiplier (p : Precision) := 1 + p.rates.ordinary + p.rates.price

theorem multiplier_nn (p : Precision) : 0 ≤ p.multiplier :=
  add_nonneg (add_nonneg zero_le_one p.rates.floor) p.rates.price_nn

end Precision

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}


def stock (j : ℕ) (P : Finset X) :=
  p.multiplier * T.reserve G j P + exp (-p.t) * p.B * T.unitsCost G j P

theorem stock_end (h : L.node j P) (hj : L.depth ≤ j) : 0 ≤ T.stock G j P := by
  obtain ⟨x, rfl⟩ := L.terminal h hj
  have hw : 0 ≤ T.windows L j p.reach {x} :=
    sum_nonneg fun _ _ => sum_nonneg fun R _ => T.information_nn R
  have hr : 0 ≤ T.reserve G j {x} := by
    simpa [reserve, energy, pairs, G.zero] using mul_nonneg p.cost_nn hw
  exact add_nonneg (mul_nonneg p.multiplier_nn hr)
    (mul_nonneg (mul_nonneg (exp_pos _).le p.arity) (T.unitsCost_nn G _ _))

theorem stock_le (h : L.node 0 P) :
    T.stock G 0 P ≤ p.multiplier * p.cost * p.reach * T.I P +
      2 * p.B * exp (-p.t) * T.shellCost G P := by
  have he : 0 ≤ T.energy G 0 P := T.pairs_nn (L.pos h) fun _ _ _ _ => sqrt_nonneg _
  have hr := (sub_le_self (p.cost * T.windows L 0 p.reach P)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) p.boundary) he)).trans
    (mul_le_mul_of_nonneg_left (T.windows_le L h p.reach) p.cost_nn)
  unfold stock reserve
  have hw := mul_le_mul_of_nonneg_left (T.root_bound G P)
    (mul_nonneg (exp_pos (-p.t)).le p.arity)
  linarith only [hw, mul_le_mul_of_nonneg_left hr p.multiplier_nn]

theorem stock_step (tests : T.Tests G) (choice : T.Selected G)
    (h : L.node j P) {F : Finset X} (hf : F ∈ L.front j 1 P)
    (leader : ∀ V ∈ L.front j 1 P, T.mass V ≤ T.mass F)
    {e : Finset X → ℝ} (hn : ∀ V ∈ L.front j 1 P, 0 ≤ e V)
    (bound : ∑ V ∈ L.front j 1 P, e V ≤ T.cutCost G h) :
    (1+p.rates.ordinary) * (T.mass P - T.mass F) +
      p.rates.price * (∑ V ∈ L.front j 1 P, e V) +
      exp (-p.t) * (∑ V ∈ L.front j 1 P, T.nodeWeight P V) +
      ∑ V ∈ L.front j 1 P, T.stock G (j+1) V ≤ T.stock G j P := by
  have hm := sub_nonneg.mpr (T.mass_mono ((L.partition h 1).sub _ hf))
  have hc : 0 ≤ T.cutCost G h := (sum_nonneg hn).trans bound
  have hr := mul_le_mul_of_nonneg_left (T.reserve_step G tests choice h hf leader) p.multiplier_nn
  have hu := mul_le_mul_of_nonneg_left (T.unit_step G h) (exp_pos (-p.t)).le
  simp only [stock, sum_add_distrib, ← mul_sum]
  unfold Precision.multiplier at hr ⊢
  linarith only [hr,hu,mul_le_mul_of_nonneg_left bound p.rates.price_nn,
    mul_nonneg p.rates.price_nn hm,mul_nonneg (add_nonneg zero_le_one p.rates.floor) hc]

end Table

end Bank

section Action

theorem Precision.cap (p : Precision) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : (p.k₀ : ℝ) < log u - log v) :
    ∃ k : ℕ, p.k₀ ≤ k ∧ k ≤ p.K ∧
      (log u - log v ≤ (k:ℝ) ∨ k = p.K) ∧ v/u ≤ exp (1-k) := by
  let J := log u - log v
  have hlo : p.k₀ ≤ ⌈J⌉₊ := by exact_mod_cast h.le.trans (Nat.le_ceil J)
  have hen : 0 ≤ J := le_trans (Nat.cast_nonneg _) h.le
  refine ⟨min ⌈J⌉₊ p.K, le_min hlo p.available, min_le_right _ _, ?_, ?_⟩
  · rcases le_total ⌈J⌉₊ p.K with h₁ | h₂
    · rw [min_eq_left h₁]
      exact Or.inl (Nat.le_ceil J)
    · exact Or.inr (min_eq_right h₂)
  have hm : ((min ⌈J⌉₊ p.K : ℕ) : ℝ) ≤ (⌈J⌉₊:ℝ) := by exact_mod_cast min_le_left _ _
  have he := hm.trans (Nat.ceil_lt_add_one hen).le
  unfold J at he
  conv_lhs => rw [← exp_log (div_pos hv hu), log_div hv.ne' hu.ne']
  exact exp_le_exp.mpr (by linarith only [he])

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}


def eligible (P V : Finset X) (j : ℕ) (e : ℝ) : Prop :=
  e = 0 ∨ ∃ k : ℝ, e = T.boundary P V k (G.near j P V k)

theorem action (tests : T.Tests G) (h : L.node j P) (F V : Finset X)
    (hv : V ∈ L.front j 1 P) :
    ∃ (n : ℕ) (e : ℝ), T.Move p.rates P F V (L.front (j+1) n V) e ∧
      T.eligible G P V j e := by
  classical
  have hvn := L.child h 1 V hv
  by_cases h0 : log (T.mass P) - log (T.mass V) ≤ (p.k₀ : ℝ)
  · exact ⟨0,0,Move.stay (L.init hvn) rfl (Or.inr h0),Or.inl rfl⟩
  have proper : V ≠ P := by
    intro he
    rw [he, sub_self] at h0
    exact h0 (Nat.cast_nonneg _)
  obtain ⟨k,hk,hK,hc,hq⟩ := p.cap (T.mass_pos (L.pos h)) (T.mass_pos (L.pos hvn))
    (lt_of_not_ge h0)
  refine ⟨p.length k,_,Move.jump proper k (exp (-(2*(k:ℝ)))) (Nat.cast_nonneg _)
    (exp_pos _).le (hc.imp_right fun he => by rw [he]; rfl)
    (L.jump_count p (fun {_ _} hn => G.thin hn) hvn k)
    (p.margin (by exact_mod_cast hk) hq)
    (G.near j P V k) (fun x _ => G.near_sub _ _ _ _ x) ?_ rfl, Or.inr ⟨k,rfl⟩⟩
  intro R hr x hx
  have sub : R ⊆ P := ((L.partition hvn _).sub R hr).trans ((L.partition h 1).sub V hv)
  obtain ⟨E,yes,no⟩ := tests h x (sub hx) k hk hK
  refine ⟨E,fun y hy => yes y (sub hy) ?_,fun y hy hout hb => no y hy ?_⟩
  · have hrn := L.child hvn _ R hr
    rw [Nat.add_assoc, p.steps hk] at hrn
    exact G.cell_radius (p.a*k) hrn hx hy
  · exact (half_le_self (exp_pos _).le).trans (G.far hy hout hb).le

end Table

end Action

section Conclusion

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}


theorem backed (tests : T.Tests G) (choice : T.Selected G) (h : L.node j P) :
    Nonempty (T.Backed L p.rates (T.stock G) j P) := by
  classical
  obtain ⟨x,hx⟩ := L.pos h
  obtain ⟨F,hf,leader⟩ := exists_max_image (L.front j 1 P) T.mass
    ⟨_,(L.atDepth h 1).cell x hx⟩
  have pick (V : Finset X) : ∃ (n : ℕ) (e : ℝ), V ∈ L.front j 1 P →
      T.Move p.rates P F V (L.front (j+1) n V) e ∧ T.eligible G P V j e := by
    by_cases hv : V ∈ L.front j 1 P
    · obtain ⟨n,e,he⟩ := T.action G tests h F V hv
      exact ⟨n,e,fun _ => he⟩
    exact ⟨0,0,fun hv' => (hv hv').elim⟩
  choose n e spec using pick
  have bounds := T.depth_boundary (L.pos h) (L.partition h 1) (G.d j)
    (L.atDepth h 1).which e (by
      intro V hv
      rcases (spec V hv).2 with he | ⟨k,he⟩
      · exact Or.inl he
      exact Or.inr ⟨k,G.near j P V k,he,fun y _ => G.near_sub _ _ _ _ y,
        fun _ hy _ hz => G.near_cut h hv hy hz⟩)
  exact ⟨{
    step := {
      first := L.front j 1 P
      leader := F
      cells := fun V => L.front (j+1) (n V) V
      error := e
      initial := L.partition h 1
      member := hf
      next := fun V hv => L.partition (L.child h 1 V hv) (n V)
      action := fun V hv => (spec V hv).1
    }
    first := rfl
    extra := n
    targets := fun _ _ => rfl
    nonnegative := bounds.1
    paid := T.stock_step G tests choice h hf leader bounds.1 bounds.2
  }⟩

/-- Shell-sensitive information bound. Input weights need not sum
to one. Entropy and information both use natural logarithms. -/
theorem entropy_bound (tests : T.Tests G) (choice : T.Selected G) (h : L.node 0 P) :
    T.H P ≤ (p.rates.price + p.multiplier * p.cost * p.reach) * T.I P +
      2 * p.B * exp (-p.t) * T.shellCost G P := by
  have he := (T.potential_le L p.rates (T.stock G)
    (fun {_ _} hn => T.backed G tests choice hn)
    (fun {_ _} hn => T.stock_end G hn) h).trans (T.stock_le G h)
  unfold potential at he
  linarith only [he]

end Table

end Conclusion

section Assemble

def Frame.Covers {X : Type*} (M : Frame X) (B : ℝ) : Prop :=
  ∀ ⦃j P⦄, M.node j P → ∃ N : Finset X, (N.card:ℝ) ≤ B ∧ Net.Cover P N (M.d j)

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (M : Frame X) (p : Precision)

def chosen (u : ℕ → Finset X → Finset (Finset X)) : Prop :=
  ∀ ⦃j P⦄, M.node j P → T.Good P (M.d j) p.B p.C (u j P)

theorem refine_all (cover : M.Covers p.B) (hc : 8*p.B ≤ p.C) :
    ∃ u, T.chosen M p u := by
  classical
  have pick (j : ℕ) (P : Finset X) :
      ∃ U, M.node j P → T.Good P (M.d j) p.B p.C U := by
    by_cases h : M.node j P
    · obtain ⟨N,hn,hcov⟩ := cover h
      obtain ⟨U,hu⟩ := T.select h.1 hcov hn hc (M.nn j) (M.reverse j) (M.triangle j)
      exact ⟨U,fun _ => hu⟩
    exact ⟨∅,fun hh => (h hh).elim⟩
  choose u hu using pick
  exact ⟨u,fun {j P} h => hu j P h⟩

variable {u : ℕ → Finset X → Finset (Finset X)}

def scheme (s : T.chosen M p u) : Scheme X where
  node := M.node
  step := u
  depth := M.depth
  pos := fun h => h.1
  terminal := fun h => M.terminal h
  split := fun h => (s h).partition
  child := by
    intro j P h V hv
    refine ⟨(s h).partition.ne V hv, ((s h).partition.sub V hv).trans h.2.1,?_⟩
    intro x hx y hy
    rw [M.double]
    linarith only [(s h).child V hv x hx y hy]

theorem scheme_first (s : T.chosen M p u) (j : ℕ) (P : Finset X) :
    (T.scheme M p s).levels.front j 1 P = u j P :=
  (T.scheme M p s).one _ _

def geometry (s : T.chosen M p u) : Geometry (T.scheme M p s).levels p where
  base := M.base
  d := M.d
  zero := M.diag
  pos := M.positive
  double := M.double
  triangle := M.triangle
  subset := fun {_ _} h => h.2.1
  small := fun {_ _} h => h.2.2
  thin := by
    intro j P h
    rw [T.scheme_first M p s]
    exact (s h).thin
  spread := by
    intro j P h
    rw [T.scheme_first M p s]
    exact (s h).spread

theorem selected (s : T.chosen M p u) : T.Selected (T.geometry M p s) := by
  intro j P h
  change T.pairs P (crossing (M.d j) (Split.address ((T.scheme M p s).levels.front j 1 P))) ≤ _
  rw [T.scheme_first M p s]
  exact (s h).choice

end Table

end Assemble

section Doubling

namespace Frame

variable {X : Type*} (M : Frame X) {x y : X} {j : ℕ} {P : Finset X}


/-- A dyadic doubling bound only on the support. The ball centres
need not be in the support. The outer scale is indexed by j. -/
def Doubling (D : ℕ) : Prop :=
  ∀ j x, ∃ U : Finset X, U.card ≤ D ∧
    ∀ y ∈ M.base, M.d j x y ≤ 1 → ∃ c ∈ U, M.d (j+1) c y ≤ 1

theorem refine_ball {D : ℕ} (hd : M.Doubling D) (n j : ℕ) (x : X) :
    ∃ N : Finset X, N.card ≤ D^n ∧
      ∀ y ∈ M.base, M.d j x y ≤ 1 → ∃ c ∈ N, M.d (j+n) c y ≤ 1 := by
  classical
  induction n generalizing j x with
  | zero => exact ⟨{x},by simp,fun y _ hy => ⟨x,mem_singleton_self x,hy⟩⟩
  | succ n ih =>
    obtain ⟨U,hu,hc⟩ := hd j x
    choose V hv using ih (j+1)
    refine ⟨U.biUnion V,?_,?_⟩
    · refine card_biUnion_le.trans ((sum_le_sum fun c _ => (hv c).1).trans ?_)
      rw [sum_const,smul_eq_mul,pow_succ']
      exact Nat.mul_le_mul_right _ hu
    · intro y hy hxy
      obtain ⟨c,hc,hyc⟩ := hc y hy hxy
      obtain ⟨a,ha,hya⟩ := (hv c).2 y hy hyc
      refine ⟨a,mem_biUnion.mpr ⟨c,hc,ha⟩,?_⟩
      rwa [show j + (n+1) = j+1+n by omega]

theorem cover {D : ℕ} (hd : M.Doubling D) {B : ℝ} (hb : ((D^3:ℕ):ℝ) ≤ B) :
    M.Covers B := by
  intro j P h
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨N,hn,hcov⟩ := M.refine_ball hd 3 j x
  refine ⟨N,(Nat.cast_le.mpr hn).trans hb,?_⟩
  intro y hy
  obtain ⟨c,hc,hcy⟩ := hcov y (h.2.1 hy) (h.2.2 x hx y hy)
  refine ⟨c,hc,?_⟩
  change M.d (j+1+1+1) c y ≤ 1 at hcy
  rw [M.double,M.double,M.double] at hcy
  linarith only [hcy]

end Frame

end Doubling

section Metric

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (M : Frame X) (p : Precision)


def occupiedCost :=
  ∑ x ∈ M.base, T.w x * (M.indices x).card

/-- Every test is a subset of the same output alphabet. No
condition on a Bayes classifier or a partition is imposed. -/
def Annuli : Prop :=
  ∀ j x, x ∈ M.base → ∀ k : ℕ, p.k₀ ≤ k → k ≤ p.K →
    ∃ E : Finset Y,
      (∀ y ∈ M.base, M.d j x y ≤ 1/(2:ℝ)^(p.a*k) → p.b ≤ T.hit y E) ∧
      (∀ y ∈ M.base, exp (-(k:ℝ))/2 ≤ M.d j x y → M.d j x y ≤ 1 →
        T.hit y E ≤ exp (-(2*(k:ℝ))))

theorem on_cells (tests : T.Annuli M p)
    {u : ℕ → Finset X → Finset (Finset X)} (s : T.chosen M p u) :
    T.Tests (T.geometry M p s) := by
  intro j P h x hx k hk hK
  change M.node j P at h
  obtain ⟨E,yes,no⟩ := tests j x (h.2.1 hx) k hk hK
  exact ⟨E, fun y hy => yes y (h.2.1 hy),fun y hy he =>
    no y (h.2.1 hy) he (h.2.2 x hx y hy)⟩

theorem net_information (hp : M.base.Nonempty) (cover : M.Covers p.B)
    (hc : 8*p.B ≤ p.C) (tests : T.Annuli M p) :
    T.H M.base ≤ (p.rates.price + p.multiplier * p.cost * p.reach) * T.I M.base +
      2 * p.B * exp (-p.t) * T.occupiedCost M := by
  obtain ⟨u,s⟩ := T.refine_all M p cover hc
  have he := T.entropy_bound (T.geometry M p s) (T.on_cells M p tests s)
    (T.selected M p s) (P := M.base) (M.root hp)
  have eq : T.shellCost (T.geometry M p s) M.base = T.occupiedCost M := by
    refine sum_congr rfl fun x hx => ?_
    have hs : (T.geometry M p s).shells x = M.indices x := by
      ext i
      simp only [Geometry.shells,Frame.indices,mem_filter,Frame.occupied,Set.mem_setOf_eq]
      rfl
    rw [hs]
  rwa [eq] at he

/-- Finite, normalised metric theorem with explicit constants and
no supplied tree. Distances in M.d j are in units of the j-th radius. -/
theorem metric_information {D : ℕ} (hp : M.base.Nonempty) (doubling : M.Doubling D)
    (hb : ((D^3:ℕ):ℝ) ≤ p.B) (hc : 8*p.B ≤ p.C) (tests : T.Annuli M p) :
    T.H M.base ≤ (p.rates.price + p.multiplier * p.cost * p.reach) * T.I M.base +
      2 * p.B * exp (-p.t) * T.occupiedCost M :=
  T.net_information M p hp (M.cover doubling hb) hc tests

end Table

end Metric

end LocalTest
end
