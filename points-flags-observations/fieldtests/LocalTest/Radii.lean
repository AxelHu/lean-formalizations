import LocalTest.Partitions

/-! # Choosing a common radius on finitely many covering balls -/

noncomputable section
open Finset Real
namespace LocalTest

section Energy

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P V : Finset X}

/-- Parent mass times the expectation for two independent points
drawn conditionally inside that parent. -/
def pairs (P : Finset X) (f : X → X → ℝ) :=
  (∑ x ∈ P, T.w x * ∑ y ∈ P, T.w y * f x y) / T.mass P

theorem pairs_mass (hp : P.Nonempty) (f : X → X → ℝ) :
    T.mass P * T.pairs P f = ∑ x ∈ P, T.w x * ∑ y ∈ P, T.w y * f x y :=
  mul_div_cancel₀ _ (T.mass_pos hp).ne'

theorem pairs_nn (hp : P.Nonempty) {f : X → X → ℝ}
    (hf : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ f x y) : 0 ≤ T.pairs P f := by
  apply div_nonneg _ (T.mass_pos hp).le
  exact sum_nonneg fun x hx => mul_nonneg (T.pos x).le (sum_nonneg fun y hy =>
    mul_nonneg (T.pos y).le (hf x hx y hy))

theorem within {f g : X → X → ℝ} (h : V ⊆ P) (x : X) (θ : ℝ)
    (outside : ∀ y ∈ P, f x y ≤ 1) (inside : ∀ y ∈ V, f x y ≤ θ * g x y) :
    ∑ y ∈ P, T.w y * f x y ≤
      T.mass P - T.mass V + θ * ∑ y ∈ V, T.w y * g x y := by
  classical
  have hu (y : X) (hy : y ∈ P) :
      T.w y * f x y ≤ T.w y -
        (if y ∈ V then T.w y else 0) +
        θ * (if y ∈ V then T.w y * g x y else 0) := by
    by_cases hey : y ∈ V
    · rw [if_pos hey, if_pos hey, sub_self, zero_add, mul_left_comm θ]
      exact mul_le_mul_of_nonneg_left (inside y hey) (T.pos y).le
    · rw [if_neg hey, if_neg hey, mul_zero, add_zero, sub_zero]
      exact mul_le_of_le_one_right (T.pos y).le (outside y hy)
  have hs := sum_le_sum hu
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr h] at hs
  exact hs

end Table

end Energy

section Mix

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P : Finset X}

/-- Finite mixtures of candidate partitions commute with averaging
over the independent pair inside a parent. -/
theorem average_pairs {ι : Type*} (I : Finset ι) (p : ι → ℝ) (f : ι → X → X → ℝ)
    (P : Finset X) :
    ∑ i ∈ I, p i * T.pairs P (f i) =
      T.pairs P (fun x y => ∑ i ∈ I, p i * f i x y) := by
  have aux {s : Finset X} (g : ι → X → ℝ) :
      ∑ i ∈ I, p i * (∑ x ∈ s, T.w x * g i x) =
        ∑ x ∈ s, T.w x * (∑ i ∈ I, p i * g i x) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold pairs
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [aux (fun i x => ∑ y ∈ P, T.w y * f i x y)]
  simp only [aux]

theorem pairs_le (hp : P.Nonempty) {f g : X → X → ℝ}
    {c : ℝ} (h : ∀ x ∈ P, ∀ y ∈ P, f x y ≤ c * g x y) :
    T.pairs P f ≤ c * T.pairs P g := by
  unfold pairs
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (T.mass_pos hp).le
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (T.pos x).le
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x hx y hy) (T.pos y).le

end Table

end Mix

section Choose

open scoped Classical in
def crossing {X : Type*} (d : X → X → ℝ) (V : X → Finset X) (x y : X) :=
  if y ∈ V x then 0 else (√(d x y))⁻¹

theorem root_cancel {s : ℝ} (hs : 0 ≤ s) : s * (√s)⁻¹ = √s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  conv_lhs => lhs; rw [← mul_self_sqrt hs]
  rw [mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr h).ne', mul_one]

theorem below_mean {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (p z : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hn : ∑ i ∈ I, p i = 1) :
    ∃ i ∈ I, z i ≤ ∑ a ∈ I, p a * z a := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image I z hI
  have he := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hmin a ha) (hp a ha)
  rw [← sum_mul, hn, one_mul] at he
  exact ⟨i, hi, he⟩

namespace Table

variable {X Y ι : Type*} [Fintype Y] (T : Table X Y)

open scoped Classical in
/-- A radius distribution with the pair separation estimate is
converted into one deterministic choice for this particular parent. -/
theorem choose {P : Finset X} (hP : P.Nonempty) {I : Finset ι} (hI : I.Nonempty)
    (p : ι → ℝ) (V : ι → X → Finset X) (d : X → X → ℝ) (C : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hn : ∑ i ∈ I, p i = 1)
    (hd : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ d x y)
    (cut : ∀ x ∈ P, ∀ y ∈ P,
      ∑ i ∈ I, p i * (if y ∈ V i x then 0 else 1) ≤ C * d x y) :
    ∃ i ∈ I, T.pairs P (crossing d (V i)) ≤ C * T.pairs P (fun x y => √(d x y)) := by
  obtain ⟨i, hi, he⟩ := below_mean hI p (fun i => T.pairs P (crossing d (V i))) hp hn
  refine ⟨i, hi, he.trans ?_⟩
  rw [T.average_pairs I p (fun a => crossing d (V a))]
  apply T.pairs_le hP
  intro x hx y hy
  have h := mul_le_mul_of_nonneg_right (cut x hx y hy) (inv_nonneg.mpr (sqrt_nonneg (d x y)))
  rw [mul_assoc C, root_cancel (hd x hx y hy), sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro j _
  unfold crossing
  split <;> simp

end Table

end Choose

section Atoms

namespace Radius


def bit (s r : ℝ) : ℝ := if s ≤ r then 1 else 0

/-- For the questions at finitely many thresholds the continuous
radius can be replaced exactly by left endpoints of intervals. -/
theorem atoms (S : Finset ℝ) (b : ℝ) (hb : ∀ r ∈ S, r ≤ b) :
    ∃ w : ℝ → ℝ, (∀ r ∈ S, 0 ≤ w r) ∧
      ∀ s ∈ S, ∑ r ∈ S, w r * bit s r = b-s := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S large ih =>
    have ha := hb a (mem_insert_self _ _)
    have na : a ∉ S := fun h => (large a h).false
    obtain ⟨w,hw,ht⟩ := ih a fun r hr => (large r hr).le
    let g (r : ℝ) := if r = a then b-a else w r
    have ga : g a = b-a := if_pos rfl
    have gs (r : ℝ) (hr : r ∈ S) : g r = w r := if_neg (large r hr).ne
    refine ⟨g,?_,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact (sub_nonneg.mpr ha).trans ga.ge
      · rw [gs r h]
        exact hw r h
    intro s hs
    rw [sum_insert na, ga]
    rcases mem_insert.mp hs with rfl | h
    · rw [sum_eq_zero (fun r hr => by simp [bit,(large r hr).not_ge])]
      simp [bit]
    · rw [sum_congr (s₂ := S) (g := fun r => w r * bit s r) rfl
        (fun r hr => by rw [gs r hr]), ht s h]
      simp only [bit, if_pos (large s h).le, mul_one]
      ring

end Radius

end Atoms

section Radius

namespace Radius


def clip (s : ℝ) := min (1/4) (max (1/8) s)

theorem bounds (s : ℝ) : 1/8 ≤ clip s ∧ clip s ≤ 1/4 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_diff {s t : ℝ} (h : s ≤ t) : clip t - clip s ≤ t - s := by
  unfold clip
  rw [min_def,min_def,max_def,max_def]
  split_ifs <;> linarith

structure Law (D : Finset ℝ) where
  S : Finset ℝ
  p : ℝ → ℝ
  ne : S.Nonempty
  interval : ∀ r ∈ S, 1/8 ≤ r ∧ r ≤ 1/4
  nn : ∀ r ∈ S, 0 ≤ p r
  total : ∑ r ∈ S, p r = 1
  tail : ∀ s ∈ D, ∑ r ∈ S, p r * bit s r = 8 * (1/4 - clip s)

theorem finite_law (D : Finset ℝ) : Nonempty (Law D) := by
  let S := insert (1/8 : ℝ) (D.image clip)
  have hem : 1/8 ∈ S := mem_insert_self _ _
  have hb (r) (hr : r ∈ S) : 1/8 ≤ r ∧ r ≤ 1/4 := by
    rcases mem_insert.mp hr with rfl | h
    · norm_num
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact bounds s
  obtain ⟨w,hw,ht⟩ := atoms S (1/4) fun r hr => (hb r hr).2
  have hw1 : ∑ r ∈ S, w r = 1/4 - 1/8 := by
    rw [← ht _ hem]
    exact sum_congr rfl fun r hr => by rw [bit, if_pos (hb r hr).1, mul_one]
  refine ⟨⟨S,fun r => 8*w r,⟨_,hem⟩,hb,fun r hr =>
    mul_nonneg (by norm_num) (hw r hr),?_,?_⟩⟩
  · rw [← mul_sum,hw1]
    norm_num
  intro s hs
  simp only [mul_assoc, ← mul_sum]
  by_cases h : 1/4 < s
  · rw [sum_eq_zero fun r hr => by simp [bit, ((hb r hr).2.trans_lt h).not_ge]]
    rw [clip, min_eq_left (h.le.trans (le_max_right (1/8) s)), sub_self]
  rw [← ht (clip s) (mem_insert_of_mem (mem_image_of_mem _ hs))]
  refine congrArg (fun a : ℝ => 8*a) (sum_congr rfl fun r hr => ?_)
  have he : clip s ≤ r ↔ s ≤ r := by
    have hh : max (1/8) s ≤ 1/4 := max_le (by norm_num) (le_of_not_gt h)
    rw [clip, min_eq_right hh, max_le_iff, and_iff_right (hb r hr).1]
  simp only [bit,he]


theorem Law.gap {D : Finset ℝ} (a : Law D) {s t : ℝ}
    (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    ∑ r ∈ a.S, a.p r * |bit s r - bit t r| ≤ 8 * (t-s) := by
  have hm (r : ℝ) : bit t r ≤ bit s r := by
    unfold bit
    split_ifs <;> first | norm_num1; done | linarith
  simp only [abs_of_nonneg (sub_nonneg.mpr (hm _)),mul_sub,sum_sub_distrib,a.tail _ hs,a.tail _ ht]
  linarith only [clip_diff h]

theorem Law.mismatch {D : Finset ℝ} (a : Law D) {s t d : ℝ}
    (hs : s ∈ D) (ht : t ∈ D) (h1 : t ≤ s+d) (h2 : s ≤ t+d) :
    ∑ r ∈ a.S, a.p r * |bit s r - bit t r| ≤ 8 * d := by
  rcases le_total s t with h | h
  · exact (a.gap hs ht h).trans (by linarith only [h1])
  simp_rw [abs_sub_comm (bit s _)]
  exact (a.gap ht hs h).trans (by linarith only [h2])

end Radius

end Radius

section Colours

namespace Colours

open scoped Classical
variable {X Z : Type*} (P : Finset X) (f : X → Z)

def fibre (a : Z) := P.filter fun x => f x = a

def cells := (P.image f).image (fibre P f)

theorem fibre_mem {x : X} (hx : x ∈ P) : x ∈ fibre P f (f x) :=
  mem_filter.mpr ⟨hx, rfl⟩

theorem nonempty {a : Z} (ha : a ∈ P.image f) : (fibre P f a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨_,fibre_mem P f hx⟩

theorem split : Split P (cells P f) := by
  refine ⟨?_,?_,?_⟩
  · intro V hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact filter_subset _ _
  · intro V hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact nonempty P f ha
  · intro g
    unfold cells
    rw [sum_image]
    · exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) g
    intro a ha b _ he
    obtain ⟨x,hx⟩ := nonempty P f ha
    have hy : x ∈ fibre P f b := he ▸ hx
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

theorem bound {N : Finset Z} (h : ∀ x ∈ P, f x ∈ N) : (cells P f).card ≤ N.card :=
  card_image_le.trans (card_le_card (image_subset_iff.mpr h))

theorem same {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    y ∈ Split.address (cells P f) x ↔ f y = f x := by
  have ha : fibre P f (f x) ∈ cells P f :=
    mem_image_of_mem _ (mem_image_of_mem _ hx)
  rw [(split P f).reads ha (fibre_mem P f hx)]
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hy,h⟩⟩

end Colours

end Colours

section Net

namespace Net

open scoped Classical
variable {X : Type*} {P N : Finset X} {d : X → X → ℝ} {x y : X} {r : ℝ}

def candidates (N : Finset X) (d : X → X → ℝ) (r : ℝ) (x : X) :=
  N.filter fun a => d a x ≤ r

def label (N : Finset X) (d : X → X → ℝ) (r : ℝ) (x : X) :=
  if h : (candidates N d r x).Nonempty then h.choose else x

def Cover (P N : Finset X) (d : X → X → ℝ) : Prop :=
  ∀ x ∈ P, ∃ c ∈ N, d c x ≤ 1/8

theorem exists_label (h : Cover P N d) (hr : 1/8 ≤ r) (hx : x ∈ P) :
    (candidates N d r x).Nonempty := by
  obtain ⟨c,hc,hd⟩ := h x hx
  exact ⟨c,mem_filter.mpr ⟨hc, hd.trans hr⟩⟩

theorem valid (h : Cover P N d) (hr : 1/8 ≤ r) (hx : x ∈ P) :
    label N d r x ∈ N ∧ d (label N d r x) x ≤ r := by
  have he := exists_label h hr hx
  rw [label,dif_pos he]
  exact mem_filter.mp he.choose_spec

theorem cut (h : Cover P N d) (hr : 1/8 ≤ r) (hx : x ∈ P)
    (he : label N d r y ≠ label N d r x) :
    1 ≤ ∑ c ∈ N, |Radius.bit (d c x) r - Radius.bit (d c y) r| := by
  have hn : candidates N d r x ≠ candidates N d r y := by
    intro eq
    apply he
    unfold label
    rw [← eq,dif_pos (exists_label h hr hx),dif_pos (exists_label h hr hx)]
  have hc : ∃ c ∈ N, Radius.bit (d c x) r ≠ Radius.bit (d c y) r := by
    by_contra! hall
    apply hn
    ext c
    simp only [candidates,mem_filter]
    by_cases hcm : c ∈ N
    · have hb := hall c hcm
      simp only [hcm,true_and]
      unfold Radius.bit at hb
      by_cases ha : d c x ≤ r <;> by_cases hb' : d c y ≤ r <;> simp [ha,hb'] at hb ⊢
    simp [hcm]
  obtain ⟨c,hc,hb⟩ := hc
  refine le_trans ?_ (single_le_sum (f := fun z => |Radius.bit (d z x) r - Radius.bit (d z y) r|)
    (fun _ _ => abs_nonneg _) hc)
  unfold Radius.bit at hb ⊢
  by_cases ha : d c x ≤ r <;> by_cases hb' : d c y ≤ r <;> simp [ha,hb'] at hb ⊢

end Net

end Net

section Separate

namespace Net

open scoped Classical
variable {X : Type*} {P N : Finset X} {d : X → X → ℝ} {x y : X} {r : ℝ}

def thresholds (P N : Finset X) (d : X → X → ℝ) := N.biUnion fun c => P.image (d c)

theorem threshold {c : X} (hc : c ∈ N) (hx : x ∈ P) : d c x ∈ thresholds P N d :=
  mem_biUnion.mpr ⟨c,hc,mem_image_of_mem _ hx⟩

theorem separate (h : Cover P N d) (a : Radius.Law (thresholds P N d))
    (sym : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hx : x ∈ P) (hy : y ∈ P) :
    ∑ r ∈ a.S, a.p r * (if y ∈ Split.address (Colours.cells P (label N d r)) x then 0 else 1)
      ≤ (8*N.card) * d x y := by
  let g (r : ℝ) (c : X) := |Radius.bit (d c x) r - Radius.bit (d c y) r|
  refine le_trans (b := ∑ r ∈ a.S, a.p r * (∑ c ∈ N, g r c)) ?_ ?_
  · apply sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (a.nn r hr)
    rw [if_congr (Colours.same P _ hx hy) rfl rfl]
    split
    · exact sum_nonneg fun _ _ => abs_nonneg _
    exact cut (y := y) h (a.interval r hr).1 hx (by assumption)
  simp only [mul_sum]
  rw [sum_comm]
  have hc (c) (hc : c ∈ N) : ∑ r ∈ a.S, a.p r * g r c ≤ 8*d x y := by
    refine a.mismatch (threshold hc hx) (threshold hc hy) (tri c x y) ?_
    rw [sym x y]
    exact tri c y x
  refine (sum_le_sum hc).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm (8 : ℝ) (N.card:ℝ),mul_assoc]

end Net

end Separate

section Select

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

open scoped Classical
variable {P : Finset X} {d : X → X → ℝ} {B C : ℝ}

structure Good (P : Finset X) (d : X → X → ℝ) (B C : ℝ) (U : Finset (Finset X)) : Prop where
  partition : Split P U
  thin : (U.card : ℝ) ≤ B
  child : ∀ V ∈ U, ∀ x ∈ V, ∀ y ∈ V, d x y ≤ 1/2
  spread : U ≠ {P} → ∀ x ∈ P, ∃ y ∈ P, 1/4 < d x y
  choice : T.pairs P (crossing d (Split.address U)) ≤ C * T.pairs P (fun x y => √(d x y))

theorem select {N : Finset X} (hp : P.Nonempty) (cov : Net.Cover P N d)
    (hb : (N.card : ℝ) ≤ B) (hc : 8*B ≤ C)
    (nn : ∀ x y, 0 ≤ d x y) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ U, T.Good P d B C U := by
  have bn : 1 ≤ B := by
    obtain ⟨x,hx⟩ := hp
    obtain ⟨c,hn,_⟩ := cov x hx
    have h := card_pos.mpr (show N.Nonempty from ⟨c,hn⟩)
    exact le_trans (by exact_mod_cast h : (1:ℝ) ≤ N.card) hb
  by_cases small : ∀ x ∈ P, ∀ y ∈ P, d x y ≤ 1/2
  · refine ⟨{P}, Split.trivial hp,by simpa using bn,?_,fun hn => (hn rfl).elim,?_⟩
    · intro V hv
      rwa [mem_singleton.mp hv]
    · apply T.pairs_le hp
      intro x hx y hy
      rw [crossing,(Split.trivial hp).reads (mem_singleton_self P) hx,if_pos hy]
      exact mul_nonneg (by linarith only [bn,hc]) (sqrt_nonneg _)
  obtain ⟨a⟩ := Radius.finite_law (Net.thresholds P N d)
  obtain ⟨r,hr,he⟩ := T.choose hp a.ne a.p
    (fun r => Split.address (Colours.cells P (Net.label N d r))) d C a.nn a.total
    (fun x _ y _ => nn x y)
    (fun x hx y hy => (Net.separate cov a sym tri hx hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hb,hc]) (nn x y)))
  have ri := a.interval r hr
  have lab := fun (x : X) (hx : x ∈ P) => Net.valid cov ri.1 hx
  refine ⟨_, Colours.split P (Net.label N d r),?_,?_,?_,he⟩
  · exact le_trans (Nat.cast_le.mpr (Colours.bound P _ (fun x hx => (lab x hx).1))) hb
  · intro V hv x hx y hy
    have h := Colours.split P (Net.label N d r)
    have px := h.sub V hv hx
    have py := h.sub V hv hy
    have eq := (Colours.same P (Net.label N d r) px py).mp (by rwa [h.reads hv hx])
    have ht := tri x (Net.label N d r x) y
    rw [sym x (Net.label N d r x)] at ht
    have h2 := (lab y py).2
    rw [eq] at h2
    linarith only [ht,h2,(lab x px).2,ri.2]
  · intro _ x _
    by_contra! ball
    apply small
    intro y hy z hz
    have ht := tri y x z
    rw [sym y x] at ht
    linarith only [ht,ball y hy,ball z hz]

end Table

end Select

end LocalTest
end
