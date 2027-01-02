import STGrids

/-! # Finite weighted selection against obstacles -/


noncomputable section
open Filter Set Topology
open scoped NNReal ENNReal

namespace Simultaneous


namespace Avoid

/-- Countable obstacles with given bounds on their diameters. -/
structure Family where
  E : ℕ → Set ℝ
  d : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ d i
  diam : ∀ i, ∀ x ∈ E i, ∀ y ∈ E i, |x-y| ≤ d i

namespace Family

variable (C : Family)

def active (P : Set ℝ) (i : ℕ) := (P ∩ C.E i).Nonempty

def budget (P : Set ℝ) (w : ℕ → ℝ) (B : ℝ) :=
  ∀ F : Finset ℕ, (∀ i ∈ F, C.active P i) → ∑ i ∈ F, w i ≤ B

def clear (P : Set ℝ) (N : ℕ) := ∀ i < N, ¬ C.active P i

def charge (s : ℝ) (i : ℕ) := C.d i ^ s

/-- A single early or large obstacle costs a full ticket. -/
def cap (N : ℕ) (s T : ℝ) (i : ℕ) :=
  if i < N then T else min T (C.charge s i)

theorem cap_pos (N : ℕ) (s : ℝ) {T : ℝ} (hT : 0 < T) (i : ℕ) :
    0 ≤ C.cap N s T i := by
  unfold cap
  split
  · exact hT.le
  · exact le_min hT.le (Real.rpow_nonneg (C.nonneg i) s)

theorem cap_le (N : ℕ) (s T : ℝ) (i : ℕ) : C.cap N s T i ≤ T := by
  unfold cap
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem uncap {P : Set ℝ} {N : ℕ} {s T : ℝ}
    (h : ∀ F : Finset ℕ, (∀ i ∈ F, C.active P i) → ∑ i ∈ F, C.cap N s T i < T) :
    C.clear P N ∧ C.budget P (C.charge s) T := by
  have hi (i) (ha : C.active P i) : C.cap N s T i < T := by
    simpa using h {i} (by simpa using ha)
  have hN : C.clear P N := by
    intro i hlt ha
    have := hi i ha
    rw [cap, if_pos hlt] at this
    exact lt_irrefl T this
  refine ⟨hN, fun F hF => ?_⟩
  apply le_trans _ (h F hF).le
  apply Finset.sum_le_sum
  intro i hmem
  have hn : ¬ i < N := fun hlt => hN i hlt (hF i hmem)
  have h₁ := hi i (hF i hmem)
  rw [cap, if_neg hn, min_lt_iff] at h₁
  rw [cap, if_neg hn, min_eq_right (h₁.resolve_left (lt_irrefl T)).le]

end Family
end Avoid

namespace Avoid

/-- Count the separated bins meeting a set of diameter at most d. -/
theorem spread {a e d : ℝ} (he : 0 < e) (hd : 0 ≤ d) (J : Finset ℕ)
    {E : Set ℝ} (hE : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ d)
    (hm : ∀ j ∈ J, ∃ x ∈ E, a + 8*e*j ≤ x ∧ x ≤ a + 8*e*j+4*e) :
    8*e*J.card ≤ d + 16*e := by
  rcases J.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith
  let m := J.min' h
  let n := J.max' h
  have hm' : m ∈ J := J.min'_mem h
  have hn' : n ∈ J := J.max'_mem h
  have hmn : m ≤ n := J.min'_le n hn'
  obtain ⟨x,hx,_,hx'⟩ := hm m hm'
  obtain ⟨y,hy,hy',_⟩ := hm n hn'
  have hc : J.card + m ≤ n + 1 := by
    have hsub : J ⊆ Finset.Icc m n := fun j hj =>
      Finset.mem_Icc.mpr ⟨J.min'_le j hj, J.le_max' j hj⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hcr : (J.card:ℝ) + m ≤ n + 1 := by exact_mod_cast hc
  have h₁ := mul_le_mul_of_nonneg_left hcr he.le
  linarith [(abs_le.mp (hE y hy x hx)).2]

/-- Count the charges over a finite collection of bins in either order. -/
theorem tally (J : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ J, ∑ i ∈ F j, w i =
      ∑ i ∈ J.biUnion F, ((J.filter (fun j => i ∈ F j)).card:ℝ) * w i := by
  calc
    _ = ∑ j ∈ J, ∑ i ∈ J.biUnion F, if i ∈ F j then w i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      have he : (J.biUnion F).filter (fun i => i ∈ F j) = F j := by
        ext i
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hi => ⟨Finset.mem_biUnion.mpr ⟨j,hj,hi⟩,hi⟩⟩
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end Avoid

namespace Avoid
namespace Family

/-- Select a bin whose total capped charge is smaller than T.
Only the active obstacles are counted. -/
theorem light (C : Family) {a e R B T : ℝ} {w : ℕ → ℝ}
    (he : 0 < e) (hsmall : 16*e ≤ R) (hT : 0 < T)
    (hw : ∀ i, 0 ≤ w i) (hcap : ∀ i, w i ≤ T)
    (hd : C.budget (Icc a (a+R)) C.d (R/16))
    (hb : C.budget (Icc a (a+R)) w B) (hcost : 128*e*B ≤ R*T) :
    ∃ b : ℝ, a ≤ b ∧ b+4*e ≤ a+R ∧
      ∀ F : Finset ℕ, (∀ i ∈ F, C.active (Icc b (b+4*e)) i) → ∑ i ∈ F, w i < T := by
  let m := ⌊R/(8*e)⌋₊
  let J := Finset.range m
  let b (j : ℕ) := a + 8*e*j
  have hr : 0 < R := by linarith
  have hm : (m:ℝ)*(8*e) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm' : R < ((m:ℝ)+1)*(8*e) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have low (j : ℕ) : a ≤ b j := le_add_of_nonneg_right (by positivity)
  have high (j) (hj : j ∈ J) : b j + 4*e ≤ a+R := by
    have h : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    unfold b
    linarith [mul_le_mul_of_nonneg_right h he.le]
  by_contra hnone
  have bad (j : ℕ) : ∃ F : Finset ℕ, j ∈ J →
      (∀ i ∈ F, C.active (Icc (b j) (b j+4*e)) i) ∧ T ≤ ∑ i ∈ F, w i := by
    by_cases hj : j ∈ J
    · have hn : ¬ (∀ F : Finset ℕ, (∀ i ∈ F, C.active (Icc (b j) (b j+4*e)) i) →
          ∑ i ∈ F, w i < T) := fun h => hnone ⟨_,low j, high _ hj,h⟩
      push Not at hn
      obtain ⟨F,hF,hT'⟩ := hn
      exact ⟨F,fun _ => ⟨hF,hT'⟩⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose F hF using bad
  let L := J.biUnion F
  have hL (i) (hi : i ∈ L) : C.active (Icc a (a+R)) i := by
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨x,hx,hx'⟩ := (hF j hj).1 i hij
    exact ⟨x,⟨(low j).trans hx.1,hx.2.trans (high j hj)⟩,hx'⟩
  have total : (m:ℝ)*T ≤ ∑ j ∈ J, ∑ i ∈ F j, w i := by
    have := Finset.sum_le_sum (s := J) fun j hj => (hF j hj).2
    simpa [J, nsmul_eq_mul] using this
  rw [tally] at total
  have hu (i : ℕ) :
      8*e * (((J.filter fun j => i ∈ F j).card:ℝ)*w i) ≤ C.d i*T + 16*e*w i := by
    have h₁ := spread (a := a) he (C.nonneg i)
      (J.filter fun j => i ∈ F j) (C.diam i) (by
        intro j hj
        obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
        obtain ⟨x,hx,hx'⟩ := (hF j hj).1 i hij
        exact ⟨x,hx',hx⟩)
    linarith [mul_le_mul_of_nonneg_right h₁ (hw i),
      mul_le_mul_of_nonneg_left (hcap i) (C.nonneg i)]
  have bound := Finset.sum_le_sum (s := L) (fun i _ => hu i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at bound
  have lo := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 8*e)
  have hi := lo.trans bound
  linarith [mul_le_mul_of_nonneg_right (hd L hL) hT.le,
    mul_le_mul_of_nonneg_left (hb L hL) he.le, mul_lt_mul_of_pos_right hm' hT,
    mul_le_mul_of_nonneg_right hsmall hT.le, mul_pos he hT]

end Family
end Avoid

namespace Avoid
namespace Family

variable (C : Family)

theorem small_tail {s B : ℝ} (hf : Summable (C.charge s)) (hB : 0 < B)
    (j : ℕ) : ∃ N ≥ j, ∀ F : Finset ℕ, (∀ i ∈ F, N ≤ i) → ∑ i ∈ F, C.charge s i ≤ B := by
  let w := C.charge s
  have he : ∀ᶠ n : ℕ in atTop, (∑' i, w i)-B < ∑ i ∈ Finset.range n, w i :=
    hf.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (sub_lt_self _ hB))
  obtain ⟨N,hj,hN⟩ := ((eventually_ge_atTop j).and he).exists
  refine ⟨N,hj,fun F hF => ?_⟩
  have hd : Disjoint F (Finset.range N) :=
    Finset.disjoint_left.mpr fun i hi h => (hF i hi).not_gt (Finset.mem_range.mp h)
  have hu : ∑ i ∈ F ∪ Finset.range N, w i ≤ ∑' i, w i :=
    hf.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (C.nonneg i) s)
  rw [Finset.sum_union hd] at hu
  change ∑ i ∈ F, w i ≤ B
  linarith

theorem cap_tail {s B : ℝ} {N : ℕ} {P : Set ℝ}
    (ht : ∀ F : Finset ℕ, (∀ i ∈ F, N ≤ i) → ∑ i ∈ F, C.charge s i ≤ B)
    {T : ℝ} (hT : 0 < T) : C.budget P (C.cap N s T) (N*T + B) := by
  intro F _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i => i < N)]
  apply add_le_add
  · have hsub : (F.filter fun i => i < N) ⊆ Finset.range N :=
      fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc
      _ ≤ ∑ _i ∈ F.filter (fun i => i < N), T := Finset.sum_le_sum fun i _ => C.cap_le _ _ _ i
      _ ≤ ∑ _i ∈ Finset.range N, T :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hT.le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hF (i) (hi : i ∈ F.filter fun i => ¬i < N) : N ≤ i :=
      not_lt.mp (Finset.mem_filter.mp hi).2
    apply le_trans _ (ht _ hF)
    apply Finset.sum_le_sum
    intro i hi
    rw [cap, if_neg (hF i hi).not_gt]
    exact min_le_right _ _

theorem cap_budget {s B : ℝ} {P : Set ℝ}
    (hb : C.budget P (C.charge s) B) (T : ℝ) : C.budget P (C.cap 0 s T) B := by
  intro F hF
  apply le_trans _ (hb F hF)
  apply Finset.sum_le_sum
  intro i _
  simp [cap]

end Family
end Avoid

namespace Avoid
namespace Family

variable (C : Family)

theorem length_budget {P : Set ℝ} {s B L R : ℝ} (hs : s ≤ 1) (hL : 0 < L)
    (hc : C.budget P (C.charge s) B)
    (hd : ∀ i, C.active P i → C.d i ≤ L)
    (hcost : L^(1-s) * B ≤ R) : C.budget P C.d R := by
  intro F hF
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hc F hF)
    (Real.rpow_pos_of_pos hL (1-s)).le).trans hcost)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ = (C.d i)^(1-s) * (C.d i)^s := by
      rw [← Real.rpow_add' (C.nonneg i) (by linarith : 1-s+s ≠ 0),
        sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (C.nonneg i) (hd i (hF i hi)) (sub_nonneg.mpr hs))
      (Real.rpow_nonneg (C.nonneg i) s)

theorem reduced {P : Set ℝ} {R B s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hR : 0 < R) (hc : C.budget P (C.charge s) B)
    (hB : B ≤ R^s/16) : C.budget P C.d (R/16) := by
  refine C.length_budget hs' hR hc ?_ ?_
  · intro i hi
    have hi' : C.d i ^ s ≤ B := by
      simpa [charge] using hc {i} (by simpa using hi)
    by_contra! h
    linarith [Real.rpow_lt_rpow hR.le h hs, Real.rpow_pos_of_pos hR s]
  · refine (mul_le_mul_of_nonneg_left hB (Real.rpow_pos_of_pos hR (1-s)).le).trans ?_
    rw [← mul_div_assoc, ← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]

end Family
end Avoid

namespace Avoid
namespace Family

variable (C : Family)

theorem pick {a R B T : ℝ} {S : Set ℝ} {e l s : ℝ} {N : ℕ}
    (hd : C.budget (Icc a (a+R)) C.d (R/16))
    (hb : C.budget (Icc a (a+R)) (C.cap N s T) B)
    (hm : mesh S e l) (he : 0 < e) (he' : 16*e ≤ R) (hT : 0 < T)
    (hcost : 128*e*B ≤ R*T) :
    ∃ b : ℝ, Icc b (b+l) ⊆ Icc a (a+R) ∧ Icc b (b+l) ⊆ S ∧
      C.clear (Icc b (b+l)) N ∧ C.budget (Icc b (b+l)) (C.charge s) T := by
  obtain ⟨x,hx,hx',h⟩ := C.light he he' hT (C.cap_pos N s hT) (C.cap_le N s T)
    hd hb hcost
  obtain ⟨b,hb,hb',hS⟩ := hm x
  refine ⟨b,Icc_subset_Icc (hx.trans hb) (hb'.trans hx'),hS,C.uncap ?_⟩
  intro F hF
  apply h F
  intro i hi
  obtain ⟨u,hu,hu'⟩ := hF i hi
  exact ⟨u,Icc_subset_Icc hb hb' hu,hu'⟩

/-- A sufficiently fine outer mesh lets us demand an arbitrarily small
multiple of the spacing as the new budget. -/
theorem first {s a R κ : ℝ} (hsum : Summable (C.charge s)) (hR : 0 < R)
    (hκ : 0 < κ) (hd : C.budget (Icc a (a+R)) C.d (R/16)) (j : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S : Set ℝ) (e l : ℝ), 0 < e → e ≤ η → mesh S e l →
      ∃ b : ℝ, Icc b (b+l) ⊆ Icc a (a+R) ∧ Icc b (b+l) ⊆ S ∧
        C.clear (Icc b (b+l)) j ∧ C.budget (Icc b (b+l)) (C.charge s) (κ*e) := by
  obtain ⟨N,hj,hN⟩ := C.small_tail hsum (by positivity : 0 < R*κ/256) j
  refine ⟨R/(256*((N:ℝ)+1)),by positivity,fun S e l he he' hm => ?_⟩
  rw [le_div_iff₀ (by positivity)] at he'
  have hm₁ : 16*e ≤ R := by
    linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) N)]
  have hcost : 128*e*(N*(κ*e)+R*κ/256) ≤ R*(κ*e) := by
    linarith [mul_le_mul_of_nonneg_right he' (mul_pos hκ he).le,
      mul_pos (mul_pos he he) hκ]
  obtain ⟨b,hb,hb',hc,hw⟩ := C.pick hd (C.cap_tail hN (mul_pos hκ he))
    hm he hm₁ (mul_pos hκ he) hcost
  exact ⟨b,hb,hb',fun i hi => hc i (lt_of_lt_of_le hi hj),hw⟩

end Family
end Avoid

end Simultaneous
