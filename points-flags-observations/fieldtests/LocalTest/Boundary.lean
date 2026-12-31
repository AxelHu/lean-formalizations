import LocalTest.Radii
import LocalTest.Rare

/-! # Pair costs, ordinary branches and contraction -/

noncomputable section
open Finset Real
namespace LocalTest

section Scale

variable {X : Type*}

theorem crossing_nn (d : X → X → ℝ) (V : X → Finset X) (x y : X) :
    0 ≤ crossing d V x y := by
  unfold crossing
  split <;> positivity

theorem root_scale (r : ℝ) : √r ≤ (3/4 : ℝ) * √(2*r) := by
  rw [sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), ← mul_assoc]
  have hh : (1 : ℝ) ≤ (3/4 : ℝ) * √2 := by
    nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), sqrt_nonneg (2:ℝ)]
  exact le_mul_of_one_le_left (sqrt_nonneg r) hh

theorem localized {d : X → X → ℝ} {V : X → Finset X} {x y : X}
    {k : ℝ} (hy : y ∉ V x) (hp : 0 < d x y) (hn : d x y ≤ exp (-k)) :
    exp (k/2) ≤ crossing d V x y := by
  rw [crossing, if_neg hy, exp_half, ← sqrt_inv]
  apply sqrt_le_sqrt
  rw [exp_neg] at hn
  exact (le_inv_comm₀ (exp_pos k) hp).mpr hn

namespace Table

variable {Y : Type*} [Fintype Y] (T : Table X Y)

def charge (P : Finset X) (d : X → X → ℝ) (V : X → Finset X) (x : X) :=
  (∑ y ∈ P, T.w y * crossing d V x y) / T.mass P

theorem charge_nn {P : Finset X} (hp : P.Nonempty)
    (d : X → X → ℝ) (V : X → Finset X) (x : X) :
    0 ≤ T.charge P d V x :=
  div_nonneg (sum_nonneg fun y _ => mul_nonneg (T.pos y).le (crossing_nn d V x y))
    (T.mass_pos hp).le

theorem charge_sum (P : Finset X) (d : X → X → ℝ) (V : X → Finset X) :
    ∑ x ∈ P, T.w x * T.charge P d V x = T.pairs P (crossing d V) := by
  simp only [charge, pairs, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

theorem nearby {P N : Finset X} (hp : P.Nonempty)
    (d : X → X → ℝ) (V : X → Finset X) (x : X) (k : ℝ) (hn : N ⊆ P)
    (h : ∀ y ∈ N, y ∉ V x ∧ 0 < d x y ∧ d x y ≤ exp (-k)) :
    exp (k/2) * (T.mass N / T.mass P) ≤ T.charge P d V x := by
  rw [charge, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (T.mass_pos hp).le
  rw [mass, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hn (f := fun y => T.w y * crossing d V x y)
    fun y _ _ => mul_nonneg (T.pos y).le (crossing_nn d V x y))
  refine sum_le_sum fun y hy => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (localized (h y hy).1 (h y hy).2.1 (h y hy).2.2) (T.pos y).le

end Table

end Scale

section Pairs

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P V N : Finset X}

theorem pair_at (B : Layer P) {x : X} (hx : x ∈ P)
    (hv : V ⊆ P) (hn : N ⊆ P) {b : ℝ} (hb : 0 ≤ b)
    (test : ∀ y ∈ P, y ∉ V → y ∉ N → T.separate B x y b) :
    b^2 * (T.mass P - T.mass V - T.mass N) ≤
      8 * (T.mass P * T.depthGain B x + ∑ R ∈ B.nodes, T.gain P R) := by
  classical
  have aux (y : X) (hy : y ∈ P) :
      b^2 * T.w y ≤ b^2 * (if y ∈ V then T.w y else 0) +
        b^2 * (if y ∈ N then T.w y else 0) +
        8 * (T.w y * T.depthGain B x + T.w y * T.depthGain B y) := by
    have hw := (T.pos y).le
    have h1 := mul_nonneg hw (T.depthGain_nn B hx)
    have h2 := mul_nonneg hw (T.depthGain_nn B hy)
    have h3 := mul_nonneg (sq_nonneg b) hw
    by_cases h : y ∈ V
    · rw [if_pos h]
      split <;> linarith only [h1, h2, h3]
    · rw [if_neg h]
      by_cases h' : y ∈ N
      · rw [if_pos h']
        linarith only [h1, h2]
      · rw [if_neg h']
        have he := T.separate_cost B hx hy hb (test y hy h h')
        linarith only [mul_le_mul_of_nonneg_right he hw]
  have hs := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
    filter_mem_eq_inter, inter_eq_right.mpr hv, inter_eq_right.mpr hn,
    sum_add_distrib, ← sum_mul, T.gain_at_depth B] at hs
  unfold mass
  linarith only [hs]

end Table

end Pairs

section Miss

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P F : Finset X}

/-- Mass that crosses a boundary at short distance. For each first
sample x the second sample is drawn independently in the same cell. -/
def short (P : Finset X) (N : X → Finset X) :=
  (∑ x ∈ P, T.w x * T.mass (N x)) / T.mass P

theorem misses (hp : P.Nonempty) (B : Layer P)
    (V N : X → Finset X) (hv : ∀ x ∈ P, V x ⊆ P) (hn : ∀ x ∈ P, N x ⊆ P)
    (hm : ∀ x ∈ P, T.mass (V x) ≤ T.mass F)
    {b : ℝ} (hb : 0 < b)
    (ht : ∀ x ∈ P, ∀ y ∈ P, y ∉ V x → y ∉ N x → T.separate B x y b) :
    T.mass P - T.mass F ≤ T.short P N +
      (16 / b^2) * ∑ R ∈ B.nodes, T.gain P R := by
  let g := ∑ R ∈ B.nodes, T.gain P R
  have aux (x : X) (hx : x ∈ P) :
      b^2 * (T.w x * (T.mass P - T.mass F) - T.w x * T.mass (N x)) ≤
      8 * (T.mass P * (T.w x * T.depthGain B x) + T.w x * g) := by
    have h1 := T.pair_at B hx (hv x hx) (hn x hx) hb.le (ht x hx)
    have h2 := mul_le_mul_of_nonneg_left (hm x hx)
      (mul_nonneg (T.pos x).le (sq_nonneg b))
    unfold g
    linarith only [mul_le_mul_of_nonneg_left h1 (T.pos x).le, h2]
  have he := sum_le_sum aux
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← sum_mul, T.gain_at_depth B] at he
  have hfirst : ∑ x ∈ P, T.w x = T.mass P := rfl
  rw [hfirst] at he
  have hid : T.short P N * T.mass P = ∑ x ∈ P, T.w x * T.mass (N x) :=
    div_mul_cancel₀ _ (T.mass_pos hp).ne'
  rw [← hid] at he
  unfold g at he
  have hmul := div_mul_cancel₀ (16:ℝ) (sq_pos_of_pos hb).ne'
  apply le_of_mul_le_mul_left _ (T.mass_pos hp)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  linarith only [he, congrArg (fun z => z * T.mass P *
    (∑ R ∈ B.nodes, T.gain P R)) hmul]

end Table

end Miss

section Control

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P : Finset X}

theorem depth_short (hp : P.Nonempty) (d : X → X → ℝ)
    (V N : X → Finset X) (k : ℝ)
    (hn : ∀ x ∈ P, N x ⊆ P)
    (h : ∀ x ∈ P, ∀ y ∈ N x, y ∉ V x ∧ 0 < d x y ∧ d x y ≤ exp (-k)) :
    exp (k/2) * T.short P N ≤ T.pairs P (crossing d V) := by
  have hg := sum_le_sum (s := P) fun x hx =>
    mul_le_mul_of_nonneg_left (T.nearby hp d V x k (hn x hx) (h x hx)) (T.pos x).le
  rw [T.charge_sum] at hg
  refine le_trans (le_of_eq ?_) hg
  simp only [short, div_eq_mul_inv, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem depth_boundary {U : Finset (Finset X)} (hp : P.Nonempty) (hu : Split P U)
    (d : X → X → ℝ) (V : X → Finset X) (e : Finset X → ℝ)
    (he : ∀ R ∈ U, e R = 0 ∨ ∃ (k : ℝ) (N : X → Finset X),
      e R = T.boundary P R k N ∧ (∀ x ∈ R, N x ⊆ P) ∧
      ∀ x ∈ R, ∀ y ∈ N x, y ∉ V x ∧ 0 < d x y ∧ d x y ≤ exp (-k)) :
    (∀ R ∈ U, 0 ≤ e R) ∧ ∑ R ∈ U, e R ≤ T.pairs P (crossing d V) := by
  constructor
  · intro R hR
    rcases he R hR with h0 | ⟨k,N,hk,_,_⟩
    · exact h0.ge
    rw [hk, boundary]
    apply sum_nonneg
    intro x _
    have hm : 0 ≤ T.mass (N x) := sum_nonneg fun y _ => (T.pos y).le
    exact mul_nonneg (T.pos x).le
      (mul_nonneg (exp_pos _).le (div_nonneg hm (T.mass_pos hp).le))
  · rw [← T.charge_sum, ← hu.sum]
    apply sum_le_sum
    intro R hR
    rcases he R hR with h0 | ⟨k,N,hk,hin,h⟩
    · rw [h0]
      exact sum_nonneg fun x _ => mul_nonneg (T.pos x).le (T.charge_nn hp d V x)
    rw [hk, boundary]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (T.nearby hp d V x k (hin x hx) (h x hx)) (T.pos x).le

end Table

end Control

section Contract

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P V : Finset X} {f g : X → X → ℝ} {θ : ℝ}

theorem group_energy (hV : V.Nonempty) (h : V ⊆ P) (ht : 0 ≤ θ)
    (hf : ∀ x ∈ P, ∀ y ∈ P, f x y ≤ 1)
    (hg : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ g x y)
    (hlink : ∀ x ∈ V, ∀ y ∈ V, f x y ≤ θ * g x y) :
    ∑ x ∈ V, T.w x * (∑ y ∈ P, T.w y * f x y) ≤
      T.mass V * (T.mass P - T.mass V) + θ * (T.mass P * T.pairs V g) := by
  have aux (x : X) (hx : x ∈ V) :
      T.w x * (∑ y ∈ P, T.w y * f x y) ≤ T.w x * (T.mass P - T.mass V) +
        θ * (T.w x * ∑ y ∈ V, T.w y * g x y) := by
    rw [mul_left_comm θ, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (T.within h x θ (hf x (h hx)) (hlink x hx)) (T.pos x).le
  have hu := sum_le_sum aux
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← T.pairs_mass hV g] at hu
  have hm := mul_le_mul_of_nonneg_right (T.mass_mono h) (T.pairs_nn hV hg)
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm ht))

theorem energy_step {U : Finset (Finset X)} {F : Finset X}
    (hp : P.Nonempty) (h : Split P U) (hl : F ∈ U) (ht : 0 ≤ θ)
    (hf : ∀ x ∈ P, ∀ y ∈ P, f x y ≤ 1)
    (hg : ∀ V ∈ U, ∀ x ∈ V, ∀ y ∈ V, 0 ≤ g x y)
    (link : ∀ V ∈ U, ∀ x ∈ V, ∀ y ∈ V, f x y ≤ θ * g x y) :
    T.pairs P f ≤ 2 * (T.mass P - T.mass F) + θ * ∑ V ∈ U, T.pairs V g := by
  have ha := sum_le_sum fun V hv =>
    T.group_energy (h.ne V hv) (h.sub V hv) ht hf (hg V hv) (link V hv)
  rw [h.sum, sum_add_distrib, ← mul_sum, ← mul_sum] at ha
  have ht' : T.mass F * T.mass F ≤ ∑ V ∈ U, T.mass V * T.mass V :=
    single_le_sum (f := fun V => T.mass V * T.mass V) (fun V _ => mul_self_nonneg _) hl
  have lin : ∑ V ∈ U, T.mass V * (T.mass P - T.mass V) =
      T.mass P * T.mass P - ∑ V ∈ U, T.mass V * T.mass V := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, T.mass_sum h]
  rw [lin, ← T.pairs_mass hp f] at ha
  apply le_of_mul_le_mul_left _ (T.mass_pos hp)
  linarith only [ha, ht', sq_nonneg (T.mass P - T.mass F)]

end Table

end Contract

end LocalTest
end
