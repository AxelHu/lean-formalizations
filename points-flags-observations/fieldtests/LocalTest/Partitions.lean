import LocalTest.Information
import Mathlib.Tactic.Choose

/-! # Partitions, ordinary frontiers and normalised distances -/

noncomputable section
open Finset Real
namespace LocalTest

section Layer

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

/-- An explicit choice of the terminal cell of each input, for
example the cell at a fixed depth of the ordinary partition. -/
structure Layer {X : Type*} (P : Finset X) where
  nodes : Finset (Finset X)
  which : X → Finset X
  cut : Split P nodes
  cell : ∀ x ∈ P, which x ∈ nodes
  reads : ∀ R ∈ nodes, ∀ x ∈ R, which x = R

variable {P : Finset X}

def depthGain (B : Layer P) (x : X) := divergence (T.law (B.which x)) (T.law P)

theorem depthGain_nn (B : Layer P) {x : X} (hx : x ∈ P) : 0 ≤ T.depthGain B x := by
  have hr := B.cut.ne _ (B.cell x hx)
  have hs := B.cut.sub _ (B.cell x hx)
  exact divergence_nonneg (T.law_nn hr) (T.law_nn (hr.mono hs))
    (T.law_ac hr hs) (T.law_norm hr) (T.law_norm (hr.mono hs))

theorem gain_at_depth (B : Layer P) :
    ∑ x ∈ P, T.w x * T.depthGain B x = ∑ R ∈ B.nodes, T.gain P R := by
  rw [← B.cut.sum]
  refine sum_congr rfl fun R hR => ?_
  rw [T.gain_eq P (B.cut.ne R hR), mass, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [depthGain, B.reads R hR x hx]

def separate (B : Layer P) (x y : X) (b : ℝ) : Prop :=
  ∃ (E : Finset Y) (u v : ℝ), b ≤ u-v ∧
    (∀ z ∈ B.which x, u ≤ T.hit z E) ∧ (∀ z ∈ B.which y, T.hit z E ≤ v)

theorem separate_cost (B : Layer P) {x y : X} (hx : x ∈ P) (hy : y ∈ P)
    {b : ℝ} (hb : 0 ≤ b) (sep : T.separate B x y b) :
    b^2 ≤ 8 * (T.depthGain B x + T.depthGain B y) := by
  obtain ⟨E,u,v,hg,hu,hv⟩ := sep
  have hr := B.cut.ne _ (B.cell x hx)
  have hs := B.cut.ne _ (B.cell y hy)
  exact T.contrast hr (B.cut.sub _ (B.cell x hx)) hs (B.cut.sub _ (B.cell y hy))
    E hb (hg.trans (sub_le_sub (T.accepted hr E hu) (T.rejected hs E hv)))

end Table

end Layer

section Levels

/-- A finite partition tree continued by singleton children. The
frontier at distance n is partitioned by the first generation.
The rolling identity is purely about sums of functions of cells. -/
structure Levels (X : Type*) where
  node : ℕ → Finset X → Prop
  front : ℕ → ℕ → Finset X → Finset (Finset X)
  depth : ℕ
  pos : ∀ {j P}, node j P → P.Nonempty
  terminal : ∀ {j P}, node j P → depth ≤ j → ∃ x, P = {x}
  init : ∀ {j P}, node j P → front j 0 P = {P}
  partition : ∀ {j P}, node j P → ∀ n, Split P (front j n P)
  child : ∀ {j P}, node j P → ∀ n, ∀ V ∈ front j n P, node (j+n) V
  roll : ∀ {j P}, node j P → ∀ n (f : Finset X → ℝ),
    ∑ V ∈ front j 1 P, ∑ R ∈ front (j+1) n V, f R = ∑ R ∈ front j (n+1) P, f R

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y) (L : Levels X)
    {P : Finset X} {j : ℕ}

theorem information_nn (P : Finset X) : 0 ≤ T.I P := by
  classical
  have hinj : Function.Injective (fun x : X => ({x} : Finset X)) := by
    intro x y h
    simpa using h
  have hs : Split P (P.image (fun x => ({x} : Finset X))) := by
    constructor
    · intro R hR
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hR
      exact singleton_subset_iff.mpr hx
    · intro R hR
      obtain ⟨x, _, rfl⟩ := mem_image.mp hR
      exact singleton_nonempty _
    · intro f
      rw [sum_image hinj.injOn]
      simp
  rw [← T.information_chain hs, sum_image hinj.injOn]
  refine sum_nonneg fun x hx => ?_
  rw [(T.terminal x).2, add_zero]
  exact T.gain_nn (singleton_nonempty _) (singleton_subset_iff.mpr hx)

def remaining (j n : ℕ) (P : Finset X) := ∑ R ∈ L.front j n P, T.I R

def windows (j d : ℕ) (P : Finset X) := ∑ n ∈ range d, T.remaining L j n P

theorem remaining_le (h : L.node j P) (n : ℕ) : T.remaining L j n P ≤ T.I P := by
  have hs := L.partition h n
  rw [← T.information_chain hs]
  exact sum_le_sum fun R hr => le_add_of_nonneg_left (T.gain_nn (hs.ne R hr) (hs.sub R hr))

theorem windows_le (h : L.node j P) (d : ℕ) :
    T.windows L j d P ≤ d * T.I P := by
  refine le_trans (sum_le_sum fun n _ => T.remaining_le L h n) ?_
  simp

end Table

end Levels

section Address

variable {X : Type*} {P : Finset X} {U : Finset (Finset X)}

namespace Split

theorem unique (h : Split P U) {x : X} (hx : x ∈ P) :
    ∃! R, R ∈ U ∧ x ∈ R := by
  classical
  have h1 := h.sum (fun y => if y = x then 1 else 0)
  simp only [sum_ite_eq', hx, if_true, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : (U.filter fun R => x ∈ R).card = 1 := by exact_mod_cast h1
  obtain ⟨R, hr⟩ := card_eq_one.mp h2
  refine ⟨R, mem_filter.mp (hr.symm ▸ mem_singleton_self R), ?_⟩
  intro V hv
  apply mem_singleton.mp
  rw [← hr]
  exact mem_filter.mpr hv

open scoped Classical in
def address (U : Finset (Finset X)) (x : X) :=
  if h : ∃ V ∈ U, x ∈ V then h.choose else ∅

theorem mem (h : Split P U) {x : X} (hx : x ∈ P) :
    address U x ∈ U ∧ x ∈ address U x := by
  have he := (h.unique hx).exists
  rw [address, dif_pos he]
  exact he.choose_spec

theorem reads (h : Split P U) {R : Finset X} (hr : R ∈ U)
    {x : X} (hx : x ∈ R) : address U x = R :=
  (h.unique (h.sub R hr hx)).unique (h.mem (h.sub R hr hx)) ⟨hr,hx⟩

end Split

namespace Levels

variable (L : Levels X) {j : ℕ}

def atDepth (h : L.node j P) (n : ℕ) : Table.Layer P where
  nodes := L.front j n P
  which := Split.address (L.front j n P)
  cut := L.partition h n
  cell := fun _ hx => ((L.partition h n).mem hx).1
  reads := fun _ hr _ hx => (L.partition h n).reads hr hx

theorem sub {n : ℕ} (h : L.node j P) {x : X} (hx : x ∈ P) :
    (L.atDepth h n).which x ⊆ P :=
  (L.partition h n).sub _ ((L.partition h n).mem hx).1

theorem here {n : ℕ} (h : L.node j P) {x : X} (hx : x ∈ P) :
    x ∈ (L.atDepth h n).which x :=
  ((L.partition h n).mem hx).2

end Levels

end Address

section Scheme

namespace Split

open scoped Classical
variable {X : Type*} {P : Finset X} {U : Finset (Finset X)}
    {W : Finset X → Finset (Finset X)}

theorem disjoint (h : Split P U) (a : ∀ V ∈ U, Split V (W V)) :
    (↑U : Set (Finset X)).PairwiseDisjoint W := by
  intro V hv V' hv' hne
  refine disjoint_left.mpr ?_
  intro R hr hr'
  obtain ⟨x,hx⟩ := (a V hv).ne R hr
  have hy := (a V hv).sub R hr hx
  exact hne ((h.unique (h.sub V hv hy)).unique ⟨hv,hy⟩ ⟨hv',(a V' hv').sub R hr' hx⟩)

theorem join (h : Split P U) (a : ∀ V ∈ U, Split V (W V)) :
    Split P (U.biUnion W) := by
  refine ⟨?_,?_,?_⟩
  · intro R hr
    obtain ⟨V,hv,hR⟩ := mem_biUnion.mp hr
    exact ((a V hv).sub R hR).trans (h.sub V hv)
  · intro R hr
    obtain ⟨V,hv,hR⟩ := mem_biUnion.mp hr
    exact (a V hv).ne R hR
  · intro f
    rw [sum_biUnion (h.disjoint a)]
    exact h.refine a f

end Split

/-- To supply every frontier and every rolling identity it suffices
to make the first refinement at each admissible parent. -/
structure Scheme (X : Type*) where
  node : ℕ → Finset X → Prop
  step : ℕ → Finset X → Finset (Finset X)
  depth : ℕ
  pos : ∀ {j P}, node j P → P.Nonempty
  terminal : ∀ {j P}, node j P → depth ≤ j → ∃ x, P = {x}
  split : ∀ {j P}, node j P → Split P (step j P)
  child : ∀ {j P}, node j P → ∀ V ∈ step j P, node (j+1) V

namespace Scheme

open scoped Classical
variable {X : Type*} (S : Scheme X) {j : ℕ} {P : Finset X}

def front (j : ℕ) : ℕ → Finset X → Finset (Finset X)
  | 0, P => {P}
  | n+1, P => (S.step j P).biUnion (front (j+1) n)

theorem one (j : ℕ) (P : Finset X) : S.front j 1 P = S.step j P := by
  simp [front]

theorem partition (h : S.node j P) (n : ℕ) : Split P (S.front j n P) := by
  induction n generalizing j P with
  | zero => exact Split.trivial (S.pos h)
  | succ n ih =>
    rw [front]
    exact (S.split h).join fun V hv => ih (S.child h V hv)

theorem later (h : S.node j P) (n : ℕ) :
    ∀ V ∈ S.front j n P, S.node (j+n) V := by
  induction n generalizing j P with
  | zero =>
    intro V hv
    rw [front] at hv
    rw [mem_singleton.mp hv]
    exact h
  | succ n ih =>
    intro R hr
    rw [front] at hr
    obtain ⟨V,hv,hR⟩ := mem_biUnion.mp hr
    rw [show j+(n+1) = j+1+n by omega]
    exact ih (S.child h V hv) R hR

def levels : Levels X where
  node := S.node
  front := S.front
  depth := S.depth
  pos := S.pos
  terminal := S.terminal
  init := fun _ => rfl
  partition := fun h => S.partition h
  child := fun h => S.later h
  roll := by
    intro j P h n f
    rw [S.one,front,sum_biUnion ((S.split h).disjoint
      (fun V hv => S.partition (S.child h V hv) n))]

end Scheme

end Scheme

section Frame

/-- The root scale has been divided out of the metric. Centres
of covering balls may belong to the ambient space. -/
structure Frame (X : Type*) where
  base : Finset X
  dist : X → X → ℝ
  zero : ∀ x, dist x x = 0
  pos : ∀ x y, x ≠ y → 0 < dist x y
  sym : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  bounded : ∀ x ∈ base, ∀ y ∈ base, dist x y ≤ 1

namespace Frame

variable {X : Type*} (M : Frame X) {x y : X} {j : ℕ} {P : Finset X}

def d (j : ℕ) (x y : X) := 2^j * M.dist x y

theorem positive (j : ℕ) (x y : X) (hne : x ≠ y) : 0 < M.d j x y :=
  mul_pos (by positivity) (M.pos x y hne)

theorem diag (j : ℕ) (x : X) : M.d j x x = 0 := by simp [d,M.zero]

theorem nn (j : ℕ) (x y : X) : 0 ≤ M.d j x y := by
  by_cases he : x = y
  · simp [he, M.diag]
  exact (M.positive j x y he).le

theorem double (j : ℕ) (x y : X) : M.d (j+1) x y = 2 * M.d j x y := by
  unfold d
  rw [pow_succ']
  ring

theorem reverse (j : ℕ) (x y : X) : M.d j x y = M.d j y x := by
  rw [d,d,M.sym x y]

theorem triangle (j : ℕ) (x y z : X) : M.d j x z ≤ M.d j x y + M.d j y z := by
  unfold d
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (M.tri _ _ _) (by positivity)

def node (j : ℕ) (P : Finset X) : Prop :=
  P.Nonempty ∧ P ⊆ M.base ∧ ∀ x ∈ P, ∀ y ∈ P, M.d j x y ≤ 1

theorem root (h : M.base.Nonempty) : M.node 0 M.base :=
  ⟨h,Subset.rfl,by simpa [d] using M.bounded⟩

def occupied (x : X) : Set ℕ :=
  {i | ∃ y ∈ M.base, 1/2 < M.d i x y ∧ M.d i x y ≤ 1}

theorem far (h : x ≠ y) : ∃ n : ℕ, ∀ i ≥ n, 1 < M.d i x y := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (M.pos x y h) (by norm_num : (2:ℝ)⁻¹ < 1)
  rw [inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity : (0:ℝ) < 2^n)] at hn
  rw [mul_comm] at hn
  exact ⟨n,fun i hi => hn.trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (M.pos x y h).le)⟩

end Frame

end Frame

section Depth

namespace Frame

variable {X : Type*} (M : Frame X) {x y : X} {j : ℕ} {P : Finset X}

theorem bound :
    ∃ m : ℕ, ∀ x ∈ M.base, ∀ y ∈ M.base, x ≠ y → ∀ i ≥ m, 1 < M.d i x y := by
  classical
  have point (x y : X) : ∃ n : ℕ, x ≠ y → ∀ i ≥ n, 1 < M.d i x y := by
    by_cases h : x = y
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨n,hn⟩ := M.far h
    exact ⟨n,fun _ => hn⟩
  choose n hn using point
  refine ⟨M.base.sup (fun x => M.base.sup (n x)),?_⟩
  intro x hx y hy he i hi
  have h1 := le_sup (f := n x) hy
  have h2 := le_sup (f := fun z => M.base.sup (n z)) hx
  exact hn x y he i (h1.trans (h2.trans hi))

def depth := M.bound.choose

theorem terminal (h : M.node j P) (hj : M.depth ≤ j) : ∃ x, P = {x} := by
  obtain ⟨x,hx⟩ := h.1
  refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨hx,?_⟩⟩
  intro y hy
  by_contra hn
  exact (M.bound.choose_spec y (h.2.1 hy) x (h.2.1 hx) hn j hj).not_ge (h.2.2 y hy x hx)

open scoped Classical in
def indices (x : X) := (range (M.depth+1)).filter (fun i => i ∈ M.occupied x)

theorem all_shells (hx : x ∈ M.base) : (M.indices x : Set ℕ) = M.occupied x := by
  ext i
  simp only [mem_coe, indices,mem_filter,mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨y,hy,hd,hs⟩
  have hn : x ≠ y := by
    intro he
    rw [he,M.diag] at hd
    norm_num at hd
  have hi : i < M.depth := lt_of_not_ge fun ge =>
    (M.bound.choose_spec x hx y hy hn i ge).not_ge hs
  omega

end Frame

end Depth

end LocalTest
end
