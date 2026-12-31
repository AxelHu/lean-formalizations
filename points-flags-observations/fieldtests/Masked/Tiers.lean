import Masked.Divergence

/-! # An integer span bound for occupied shells, independent of support size -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Sparse

open Finset
namespace Scale
variable {s : Finset ℕ} {a : ℕ → ℝ}

structure Sparse (s : Finset ℕ) (a : ℕ → ℝ) : Prop where
  pos : ∀ i ∈ s, 0 < a i
  gap : ∀ i ∈ s, ∀ j ∈ s, i < j → 2 * a j < a i

theorem Sparse.tail_sum (h : Sparse s a) (t : Finset ℕ) (ht : t ⊆ s)
    {r : ℝ} (hr : 0 < r) (hb : ∀ j ∈ t, 2 * a j < r) :
    ∑ j ∈ t, a j < r := by
  induction t using Finset.induction_on_min generalizing r with
  | empty => simpa
  | insert i t hi ih =>
    have hn : i ∉ t := fun hin => (hi _ hin).false
    have hit := mem_insert_self i t
    have sub : t ⊆ s := Finset.Subset.trans (subset_insert i t) ht
    have hu := ih sub (h.pos i (ht hit)) fun j hj => h.gap i (ht hit) j (sub hj) (hi j hj)
    rw [sum_insert hn]
    linarith [hb i hit]

theorem Sparse.different (h : Sparse s a) {u v : Finset ℕ} (hu : u ⊆ s) (hv : v ⊆ s)
    {i : ℕ} (hi : i ∈ u \ v) (hle : ∀ j ∈ v \ u, i ≤ j) :
    ∑ j ∈ v, a j < ∑ j ∈ u, a j := by
  have hi' := mem_sdiff.mp hi
  have h1 := h.tail_sum (v \ u) (Finset.Subset.trans sdiff_subset hv) (h.pos i (hu hi'.1)) (by
    intro j hj
    have hj' := mem_sdiff.mp hj
    have hne : i ≠ j := fun e => hi'.2 (e.symm ▸ hj'.1)
    exact h.gap _ (hu hi'.1) _ (hv hj'.1) ((hle j hj).lt_of_ne hne))
  have h2 := single_le_sum (f := a) (fun j hj => (h.pos _ (hu (mem_sdiff.mp hj).1)).le) hi
  have hv' := sum_sdiff_eq_sub (f := a) (inter_subset_right (s₁ := u) (s₂ := v))
  have hu' := sum_sdiff_eq_sub (f := a) (inter_subset_left (s₁ := u) (s₂ := v))
  rw [sdiff_inter_self_right] at hv'
  rw [sdiff_inter_self_left] at hu'
  linarith

theorem Sparse.unique (h : Sparse s a) {u v : Finset ℕ} (hu : u ⊆ s) (hv : v ⊆ s)
    (he : ∑ j ∈ u, a j = ∑ j ∈ v, a j) : u = v := by
  by_contra hn
  let t := (u \ v) ∪ (v \ u)
  have ht : t.Nonempty := by
    by_cases hsub : u ⊆ v
    · exact (sdiff_nonempty.mpr (fun hx => hn (Finset.Subset.antisymm hsub hx))).mono subset_union_right
    exact (sdiff_nonempty.mpr hsub).mono subset_union_left
  rcases mem_union.mp (min'_mem t ht) with hi|hi
  · exact (h.different hu hv hi (fun j hj => min'_le t j (mem_union_right _ hj))).ne he.symm
  exact (h.different hv hu hi (fun j hj => min'_le t j (mem_union_left _ hj))).ne he

end Scale

end Sparse

section Span

open Finset
namespace Scale

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {H : ℕ}

def Span (v : ι → ℝ) (H : ℕ) (x : ℝ) : Prop :=
  ∃ c : ι → ℤ, (∀ j, |c j| ≤ (H:ℤ)) ∧ ∑ j, (c j:ℝ) * v j = x

theorem Span.sub {x y : ℝ} (hx : Span v H x) (hy : Span v H y) :
    Span v (2*H) (x-y) := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  refine ⟨fun j => p j - q j,fun j => ?_,?_⟩
  · apply (abs_sub _ _).trans
    push_cast
    rw [two_mul]
    exact add_le_add (hp j) (hq j)
  simp only [Int.cast_sub,sub_mul,sum_sub_distrib,hx,hy]

variable {s : Finset ℕ} {a : ℕ → ℝ}

theorem Sparse.count (h : Sparse s a) (ha : ∀ i ∈ s, Span v H (a i)) :
    2^s.card ≤ (2 * s.card * H + 1) ^ Fintype.card ι := by
  classical
  unfold Span at ha
  choose! c hc he using ha
  let R : ℤ := (s.card:ℤ) * H
  let B := Finset.Icc (-R) R
  let f : ↥s.powerset → ι → ↥B := fun u j => ⟨∑ i ∈ u.val, c i j,by
    have hu := mem_powerset.mp u.property
    have h1 := abs_sum_le_sum_abs (fun i => c i j) u.val
    have h2 := sum_le_card_nsmul u.val (fun i => |c i j|) (H:ℤ) (fun i hi => hc i (hu hi) j)
    rw [nsmul_eq_mul] at h2
    have h3 : (u.val.card:ℤ) ≤ s.card := by exact_mod_cast Finset.card_le_card hu
    exact Finset.mem_Icc.mpr (abs_le.mp
      (h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))))
    ⟩
  have read (u : ↥s.powerset) :
      ∑ i ∈ u.val, a i = ∑ j, ((f u j).val:ℝ) * v j := by
    calc
      _ = ∑ i ∈ u.val, ∑ j, (c i j:ℝ) * v j :=
        sum_congr rfl fun i hi => (he i (mem_powerset.mp u.property hi)).symm
      _ = _ := by
        rw [sum_comm]
        simp only [f,Int.cast_sum,sum_mul]
  have hf : Function.Injective f := by
    intro u w hu
    apply Subtype.ext
    refine h.unique (mem_powerset.mp u.property) (mem_powerset.mp w.property) ?_
    rw [read,read,hu]
  have hle := Fintype.card_le_of_injective f hf
  have hB : B.card = 2 * s.card * H + 1 := by
    rw [show B = Finset.Icc (-R) R from rfl,Int.card_Icc]
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by unfold R; linarith [show (0:ℤ) ≤ ↑s.card * ↑H by positivity])]
    unfold R
    push_cast
    ring
  simpa only [Fintype.card_fun,Fintype.card_coe,card_powerset,hB] using hle

end Scale

end Span

section Absorb

namespace Scale

/-- One integer division absorbs the size of the subset into its
own bound. No ambient bound on the number of distances is used. -/
theorem absorb {r d H h m : ℕ} (hn : 2^r ≤ (2*r*H+1)^d)
    (hd : d ≤ 2^m) (hh : H ≤ 2^h) : r ≤ 2*d*(3+m+h) := by
  by_cases he : d = 0
  · rw [he,pow_zero] at hn
    have : r ≤ 0 := by
      apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
      exact hn
    omega
  let t := r/(2*d)
  have ht : 2*d*t ≤ r := Nat.mul_div_le _ _
  have hr : r ≤ 2*2^m*2^t := by
    have hi : r < 2*d*(t+1) := by
      have hx := Nat.mod_lt r (by omega : 0 < 2*d)
      have hy : r % (2*d) + 2*d*t = r := Nat.mod_add_div _ _
      rw [mul_add,mul_one]
      omega
    exact hi.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd)
      (show t+1 ≤ 2^t from Nat.lt_two_pow_self))
  have hb : 2*r*H+1 ≤ 2^(3+m+h+t) := by
    have hc := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hh
    have hp : 0 < 2^m*2^h*2^t := by positivity
    rw [pow_add,pow_add,pow_add]
    nlinarith only [hc,hp]
  have hu : r ≤ (3+m+h+t)*d := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
    rw [pow_mul]
    exact hn.trans (Nat.pow_le_pow_left hb _)
  nlinarith only [hu,ht]

end Scale

end Absorb

section Tiers

open Finset
namespace Scale

variable {X ι : Type*} [Fintype ι] {M : Frame X} {v : ι → ℝ} {H h m : ℕ}

def Generated (M : Frame X) (v : ι → ℝ) (H : ℕ) : Prop :=
  ∀ x ∈ M.base, ∀ y ∈ M.base, Span v H (M.dist x y)

theorem separated {x y z : X} {i j : ℕ} (hi : 1/2 < M.d i x y) (hj : M.d j x z ≤ 1)
    (hn : i+2 ≤ j) : 2 * M.dist x z < M.dist x y := by
  have hp : 0 ≤ M.dist x z := by simpa [Frame.d] using M.nn 0 x z
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hp
  rw [pow_add] at hs
  rw [Frame.d] at hi hj
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^i)
  linarith

theorem one_tier (g : Generated M v H) (hh : H ≤ 2^h) (hd : Fintype.card ι ≤ 2^m)
    {x : X} (hx : x ∈ M.base) (s : Finset ℕ)
    (hs : s ⊆ M.indices x) (he : ∀ i ∈ s, ∀ j ∈ s, i < j → i+2 ≤ j) :
    s.card ≤ 2 * Fintype.card ι * (3+m+h) := by
  classical
  have hr (i) (hi : i ∈ s) : ∃ y ∈ M.base, 1/2 < M.d i x y ∧ M.d i x y ≤ 1 := by
    have hp : i ∈ (M.indices x : Set ℕ) := hs hi
    rw [M.all_shells hx] at hp
    exact hp
  letI : Nonempty X := ⟨x⟩
  choose! y hy hlo hhi using hr
  let a := fun i => M.dist x (y i)
  have ha : Sparse s a := by
    constructor
    · intro i hi
      apply M.pos
      intro e
      have hv := hlo i hi
      rw [← e,M.diag] at hv
      norm_num at hv
    exact fun i hi j hj e => separated (hlo _ hi) (hhi _ hj) (he i hi j hj e)
  exact absorb (ha.count fun i hi => g x hx _ (hy _ hi)) hd hh

theorem tiers (g : Generated M v H) (hh : H ≤ 2^h) (hd : Fintype.card ι ≤ 2^m)
    {x : X} (hx : x ∈ M.base) :
    (M.indices x).card ≤ 4 * Fintype.card ι * (3+m+h) := by
  let s := M.indices x
  let p := fun i : ℕ => i % 2 = 0
  have even := one_tier g hh hd hx (s.filter p) (filter_subset _ _) (by
    simp only [mem_filter,p]
    intros
    omega)
  have odd := one_tier g hh hd hx (s.filter (fun i => ¬ p i)) (filter_subset _ _) (by
    simp only [mem_filter,p]
    intros
    omega)
  change s.card ≤ _
  rw [← card_filter_add_card_filter_not p]
  linarith only [even,odd]

end Scale

end Tiers

section Price

namespace Scale

/-- d controls the polynomial factor and coefficient height.
q is paid once for each outlying position, and once for the chart.
Its size must not depend on the choice of the finite core. -/
def width (d q n r : ℕ) := (n+1)^d * q^(r+1)

def Capacity {X : Type*} (M : Frame X) (d q n r : ℕ) : Prop :=
  ∃ W : Finset ℝ, W.card ≤ width d q n r ∧
    Generated M (fun z : ↥W => z.val) (2^(d*(n+1)))

def price (d q n r : ℕ) := 4 * (3+2*d+q) * q * (n+1)^(d+1) * q^r

theorem width_le {d q n r : ℕ} (hr : r ≤ n) :
    width d q n r ≤ 2^((d+q)*(n+1)) := by
  have h : n+1 ≤ 2^(n+1) := Nat.lt_two_pow_self.le
  unfold width
  rw [add_mul,Nat.mul_comm d,pow_add (2:ℕ),pow_mul,pow_mul]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left h _)
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le (r+1)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hr 1))

theorem Capacity.bound {X : Type*} {M : Frame X} {d q n r : ℕ}
    (hc : Capacity M d q n r) (hr : r ≤ n) {x : X} (hx : x ∈ M.base) :
    (M.indices x).card ≤ price d q n r := by
  obtain ⟨W,hw,g⟩ := hc
  rw [← Fintype.card_coe] at hw
  have hu := tiers g le_rfl (hw.trans (width_le hr)) hx
  have he : 3 + (d+q)*(n+1) + d*(n+1) ≤ (3+2*d+q)*(n+1) := by nlinarith
  apply hu.trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hw) he).trans
  unfold width price
  rw [pow_succ,pow_succ]
  exact le_of_eq (by ring)

theorem Capacity.mean {X Y : Type*} [MeasurableSpace Y] {M : Frame X} {d q n r : ℕ}
    (hc : Capacity M d q n r) (hr : r ≤ n) {A : Channel X Y} (hn : A.normalized M.base) :
    A.shells M ≤ price d q n r := by
  calc
    A.shells M ≤ ∑ x ∈ M.base, (A.weight x:ℝ) * (price d q n r:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.bound hr hx) (NNReal.coe_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,hn,one_mul]

end Scale

end Price

end LocalTest.Masked
end
