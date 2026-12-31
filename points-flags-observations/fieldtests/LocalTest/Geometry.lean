import LocalTest.Boundary

/-! # Shell counts and the information kept in a fixed window -/

noncomputable section
open Finset Real
namespace LocalTest

section Geometry

/-- d j is distance in units of the j-th radius. The first index
is the initial scale of the given support. -/
structure Geometry {X : Type*} (L : Levels X) (p : Precision) where
  base : Finset X
  d : ℕ → X → X → ℝ
  zero : ∀ j x, d j x x = 0
  pos : ∀ j x y, x ≠ y → 0 < d j x y
  double : ∀ j x y, d (j+1) x y = 2 * d j x y
  triangle : ∀ j x y z, d j x z ≤ d j x y + d j y z
  subset : ∀ ⦃j P⦄, L.node j P → P ⊆ base
  small : ∀ ⦃j P⦄, L.node j P → ∀ x ∈ P, ∀ y ∈ P, d j x y ≤ 1
  thin : ∀ ⦃j P⦄, L.node j P → ((L.front j 1 P).card : ℝ) ≤ p.B
  spread : ∀ ⦃j P⦄, L.node j P → L.front j 1 P ≠ {P} →
    ∀ x ∈ P, ∃ y ∈ P, 1/4 < d j x y

namespace Geometry

variable {X : Type*} {L : Levels X} {p : Precision} (G : Geometry L p) {j : ℕ} {P : Finset X}

theorem nn (j : ℕ) (x y : X) : 0 ≤ G.d j x y := by
  by_cases e : x = y
  · simp [e, G.zero]
  exact (G.pos j x y e).le

theorem ratio (j n : ℕ) (x y : X) : G.d (j+n) x y = (2:ℝ)^n * G.d j x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, G.double, ih, pow_succ]
    ring

theorem cell_radius (n : ℕ) (h : L.node (j+n) P)
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    G.d j x y ≤ 1 / (2:ℝ)^n := by
  have he := G.small h x hx y hy
  rw [G.ratio] at he
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by rwa [mul_comm])

end Geometry

end Geometry

section Shell

namespace Geometry

variable {X : Type*} {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}

open scoped Classical in
def shells (x : X) := (range (L.depth+1)).filter fun i =>
  ∃ y ∈ G.base, 1/2 < G.d i x y ∧ G.d i x y ≤ 1

theorem adjacent (h : L.node j P) (real : L.front j 1 P ≠ {P}) {x : X} (hx : x ∈ P) :
    j ∈ G.shells x ∨ j+1 ∈ G.shells x := by
  classical
  obtain ⟨y,hy,hd⟩ := G.spread h real x hx
  have hj : j < L.depth := by
    by_contra! hn
    obtain ⟨a, rfl⟩ := L.terminal h hn
    rw [mem_singleton.mp hx, mem_singleton.mp hy, G.zero] at hd
    norm_num at hd
  by_cases he : 1/2 < G.d j x y
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),y,G.subset h hy,he,
      G.small h x hx y hy⟩)
  · apply Or.inr
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),y,G.subset h hy,?_⟩
    rw [G.double]
    constructor <;> linarith

def left (j : ℕ) (x : X) : ℝ := ∑ i ∈ G.shells x, if j ≤ i then 1 else 0

def units (j : ℕ) (x : X) := G.left j x + G.left (j+1) x

theorem left_drop (j : ℕ) (x : X) :
    G.left j x = (if j ∈ G.shells x then 1 else (0:ℝ)) + G.left (j+1) x := by
  have he (i : ℕ) : (if j ≤ i then (1:ℝ) else 0) =
      (if i = j then 1 else 0) + (if j+1 ≤ i then 1 else 0) := by
    split_ifs <;> first | omega | norm_num
  unfold left
  conv_lhs =>
    arg 2
    ext i
    rw [he]
  rw [sum_add_distrib, sum_ite_eq']

theorem units_nonneg (j : ℕ) (x : X) : 0 ≤ G.units j x := by
  have h (i : ℕ) : 0 ≤ G.left i x := sum_nonneg fun _ _ => by split <;> norm_num
  exact add_nonneg (h _) (h _)

theorem units_bound (x : X) : G.units 0 x ≤ 2 * (G.shells x).card := by
  have h (i : ℕ) : G.left i x ≤ (G.shells x).card := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun a _ => ?_)).trans ?_
    · split <;> norm_num
    · simp
  unfold units
  linarith only [h 0, h 1]

theorem decrease (j : ℕ) (x : X) : G.units (j+1) x ≤ G.units j x := by
  have h1 := G.left_drop j x
  have h2 := G.left_drop (j+1) x
  unfold units
  split_ifs at h1 h2 <;> linarith only [h1,h2]

theorem spend (h : L.node j P) (real : L.front j 1 P ≠ {P}) {x : X} (hx : x ∈ P) :
    1 + G.units (j+1) x ≤ G.units j x := by
  have h1 := G.left_drop j x
  have h2 := G.left_drop (j+1) x
  unfold units
  rcases G.adjacent h real hx with he | he
  · rw [if_pos he] at h1
    split_ifs at h2 <;> linarith only [h1,h2]
  · rw [if_pos he] at h2
    split_ifs at h1 <;> linarith only [h1,h2]

end Geometry

end Shell

section Tests

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}

/-- A test is a subset of the common finite observation space. The
wording uses just the arithmetic progression of precisions a*k. -/
def Tests : Prop :=
  ∀ ⦃j P⦄, L.node j P → ∀ x ∈ P, ∀ k : ℕ, p.k₀ ≤ k → k ≤ p.K →
    ∃ E : Finset Y,
      (∀ y ∈ P, G.d j x y ≤ 1/(2:ℝ)^(p.a*k) → p.b ≤ T.hit y E) ∧
      (∀ y ∈ P, exp (-(k:ℝ))/2 ≤ G.d j x y → T.hit y E ≤ exp (-(2*(k:ℝ))))

def Selected : Prop :=
  ∀ ⦃j P⦄ (h : L.node j P),
    T.pairs P (crossing (G.d j) (L.atDepth h 1).which) ≤
      p.C * T.pairs P (fun x y => √(G.d j x y))

theorem apart (tests : T.Tests G) (h : L.node j P) {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) (far : exp (-(p.k₀:ℝ)) < G.d j x y) :
    T.separate (L.atDepth h p.reach) x y (p.b/2) := by
  obtain ⟨E, ha, hr⟩ := tests h x hx p.k₀ le_rfl p.available
  refine ⟨E,p.b,exp (-(2*(p.k₀:ℝ))),by linarith only [p.false_rate],?_,?_⟩
  · intro z hz
    have hs := L.child h p.reach _ ((L.atDepth h p.reach).cell x hx)
    exact ha z (L.sub h hx hz) (G.cell_radius p.reach hs (L.here h hx) hz)
  · intro z hz
    have hs := L.child h p.reach _ ((L.atDepth h p.reach).cell y hy)
    have hd := (G.cell_radius p.reach hs hz (L.here h hy)).trans
      (p.spacing p.k₀ le_rfl p.available)
    exact hr z (L.sub h hy hz) (by linarith only [hd, far, G.triangle j x z y])

end Table

end Tests

section Near

namespace Geometry

variable {X : Type*} {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P V : Finset X}

open scoped Classical
def near (j : ℕ) (P V : Finset X) (k : ℝ) (x : X) :=
  P.filter fun y => y ∉ V ∧ G.d j x y ≤ exp (-k)

theorem near_sub (j : ℕ) (P V : Finset X) (k : ℝ) (x : X) :
    G.near j P V k x ⊆ P := filter_subset _ _

theorem near_cut (h : L.node j P) (hv : V ∈ L.front j 1 P)
    {x y : X} (hx : x ∈ V) {k : ℝ} (hy : y ∈ G.near j P V k x) :
    y ∉ (L.atDepth h 1).which x ∧ 0 < G.d j x y ∧ G.d j x y ≤ exp (-k) := by
  obtain ⟨_, he, hd⟩ := mem_filter.mp hy
  rw [(L.atDepth h 1).reads V hv x hx]
  exact ⟨he, G.pos j x y (fun e => he (e ▸ hx)), hd⟩

theorem far {x y : X} {k : ℝ} (hy : y ∈ P) (hv : y ∉ V)
    (hn : y ∉ G.near j P V k x) : exp (-k) < G.d j x y :=
  lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hy,hv,he⟩))

def smallPairs (h : L.node j P) (x : X) :=
  G.near j P ((L.atDepth h 1).which x) p.k₀ x

end Geometry

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}

def cutCost (h : L.node j P) :=
  T.pairs P (crossing (G.d j) (L.atDepth h 1).which)

theorem short_paid (h : L.node j P) :
    exp ((p.k₀:ℝ)/2) * T.short P (G.smallPairs h) ≤ T.cutCost G h := by
  refine T.depth_short (L.pos h) (G.d j) (L.atDepth h 1).which _ _
    (fun x _ => G.near_sub _ _ _ _ x) ?_
  intro x hx y hy
  exact G.near_cut h ((L.atDepth h 1).cell x hx) (L.here h hx) hy

theorem split_paid (tests : T.Tests G) (h : L.node j P) {F : Finset X}
    (leader : ∀ V ∈ L.front j 1 P, T.mass V ≤ T.mass F) :
    T.mass P - T.mass F ≤ T.short P (G.smallPairs h) +
      (16 / (p.b/2)^2) * ∑ R ∈ L.front j p.reach P, T.gain P R := by
  refine T.misses (L.pos h) (L.atDepth h p.reach) (L.atDepth h 1).which (G.smallPairs h)
    (fun _ hx => L.sub h hx) (fun x _ => G.near_sub _ _ _ _ x)
    (fun x hx => leader _ ((L.atDepth h 1).cell x hx)) (half_pos p.positive) ?_
  intro x hx y hy he hn
  exact T.apart G tests h hx hy (G.far hy he hn)

end Table

end Near

section Windows

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (L : Levels X) {j : ℕ} {P : Finset X}

/-- The store of remaining information pays exactly for one
fixed-depth observation. It works even at a repeated cell. -/
theorem windows_drop (h : L.node j P) (d : ℕ) :
    T.windows L j d P - ∑ V ∈ L.front j 1 P, T.windows L (j+1) d V =
      ∑ R ∈ L.front j d P, T.gain P R := by
  have hs := T.information_chain (L.partition h d)
  rw [sum_add_distrib] at hs
  have hz : T.remaining L j 0 P = T.I P := by simp [remaining, L.init h]
  have hr : ∑ V ∈ L.front j 1 P, T.windows L (j+1) d V =
      ∑ n ∈ range d, T.remaining L j (n+1) P := by
    unfold windows remaining
    rw [sum_comm]
    exact sum_congr rfl fun n _ => L.roll h n T.I
  have hshift := (sum_range_succ (T.remaining L j · P) d).symm.trans
    (sum_range_succ' (T.remaining L j · P) d)
  change (∑ n ∈ range d, T.remaining L j n P) + T.remaining L j d P =
    (∑ n ∈ range d, T.remaining L j (n+1) P) + T.remaining L j 0 P at hshift
  change (∑ R ∈ L.front j d P, T.gain P R) + T.remaining L j d P = T.I P at hs
  rw [hr, windows]
  linarith only [hs, hz, hshift]

end Table

namespace Levels

variable {X : Type*} (L : Levels X) {j : ℕ} {P : Finset X}

/-- A bound at one level can be iterated to any frontier, with
a separate iteration count in each subtree. -/
theorem later {Z : ℕ → Finset X → ℝ}
    (step : ∀ ⦃i V⦄, L.node i V → ∑ R ∈ L.front i 1 V, Z (i+1) R ≤ Z i V)
    (h : L.node j P) (n : ℕ) :
    ∑ R ∈ L.front j n P, Z (j+n) R ≤ Z j P := by
  induction n generalizing j P with
  | zero => simp [L.init h]
  | succ n ih =>
    rw [← L.roll h n, show j + (n+1) = j+1+n by omega]
    exact (sum_le_sum fun V hv => ih (L.child h 1 V hv)).trans (step h)

end Levels

end Windows

section Balance

namespace Precision

def cost (p : Precision) := (1 + 16*p.C) * (16 / (p.b/2)^2)

theorem cost_nn (p : Precision) : 0 ≤ p.cost := by
  have hc := p.boundary
  unfold cost
  positivity

/-- The boundary probability, the price of short pairs and the
contracting mean distance are used together, with no scale sum. -/
theorem balance (p : Precision) {m B N F F' g : ℝ}
    (hm : m ≤ N + (16 / (p.b/2)^2) * g)
    (hn : 0 ≤ N) (hs : exp ((p.k₀:ℝ)/2) * N ≤ B)
    (hc : B ≤ p.C * F) (hf : F ≤ 2*m + (3/4)*F') :
    m + B + (6*p.C) * (F-F') ≤ p.cost * g := by
  have hr : 0 ≤ 1 + 16*p.C := by linarith only [p.boundary]
  have h1 := mul_le_mul_of_nonneg_left hm hr
  have h2 := (mul_le_mul_of_nonneg_right p.absorb hn).trans hs
  have h3 := mul_le_mul_of_nonneg_left hf p.boundary
  unfold cost
  linarith only [h1,h2,hc,h3]

end Precision

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    {L : Levels X} {p : Precision} (G : Geometry L p)
    {j : ℕ} {P : Finset X}

def energy (j : ℕ) (P : Finset X) := T.pairs P (fun x y => √(G.d j x y))

def reserve (j : ℕ) (P : Finset X) :=
  p.cost * T.windows L j p.reach P - 6*p.C * T.energy G j P

theorem shrink (h : L.node j P) {F : Finset X} (hf : F ∈ L.front j 1 P) :
    T.energy G j P ≤ 2 * (T.mass P - T.mass F) +
      (3/4) * ∑ V ∈ L.front j 1 P, T.energy G (j+1) V := by
  refine T.energy_step (L.pos h) (L.partition h 1) hf (by norm_num) ?_ ?_ ?_
  · exact fun x hx y hy => (sqrt_le_sqrt (G.small h x hx y hy)).trans (le_of_eq sqrt_one)
  · exact fun _ _ _ _ _ _ => sqrt_nonneg _
  · intro V hv x hx y hy
    rw [G.double]
    exact root_scale _

theorem reserve_step (tests : T.Tests G) (choice : T.Selected G)
    (h : L.node j P) {F : Finset X} (hf : F ∈ L.front j 1 P)
    (leader : ∀ V ∈ L.front j 1 P, T.mass V ≤ T.mass F) :
    T.mass P - T.mass F + T.cutCost G h + ∑ V ∈ L.front j 1 P, T.reserve G (j+1) V ≤
      T.reserve G j P := by
  have hn : 0 ≤ T.short P (G.smallPairs h) := by
    apply div_nonneg _ (T.mass_pos (L.pos h)).le
    exact sum_nonneg fun x _ => mul_nonneg (T.pos x).le (sum_nonneg fun y _ => (T.pos y).le)
  have hb := p.balance (T.split_paid G tests h leader) hn (T.short_paid G h)
    (choice h) (T.shrink G h hf)
  rw [← T.windows_drop L h] at hb
  simp only [reserve, sum_sub_distrib, ← mul_sum]
  simp only [energy] at hb ⊢
  linarith only [hb]

end Table

end Balance

end LocalTest
end
