import FirstCut.Grid

/-! # Short digits and intersections with scalar lines -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Branch

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

/-- The word preceding digit n. Zeros are used for its padding. -/
def history (n : ℕ) (x : Address d) : Address d :=
  fun i ↦ if i.val < n then x i else 0

def node (S : Finset A) (f : A → Address d) (n : ℕ) (x : Address d) :=
  S.filter (fun a ↦ history n (f a) = x)

/-- Assign a fine atom to a coordinate whenever the next digit costs
strictly less than log T for the uniform distribution on atoms. -/
def assigned (S : Finset A) (f : A → Address d) (T : ℝ) (i : Fin d) :=
  S.filter fun a ↦
    ((node S f i.val (history i.val (f a))).card : ℝ) <
      T * (node S f (i.val+1) (history (i.val+1) (f a))).card

lemma covers (hT : 0 ≤ T) (hs : (S.card : ℝ) < T^d) (a : A) (ha : a ∈ S) :
    ∃ i, a ∈ assigned S f T i := by
  by_contra! hc
  let N (n : ℕ) : ℝ := (node S f n (history n (f a))).card
  have hl : ∀ n, n ≤ d → T^n * N n ≤ (S.card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero,one_mul]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    | succ n ih =>
      intro hn
      have h : T * N (n+1) ≤ N n := le_of_not_gt fun ht ↦
        hc ⟨n,hn⟩ (mem_filter.mpr ⟨ha,ht⟩)
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg hT _)).trans
        (ih (Nat.le_of_succ_le hn))
  have hp : 1 ≤ N d := Nat.one_le_cast.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  exact hs.not_ge ((le_mul_of_one_le_right (pow_nonneg hT _) hp).trans (hl d le_rfl))

end Branch

section Digits

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

variable {i : Fin d} {z : Address d}

/-- The possible i-th digits of assigned atoms over a fixed prefix. -/
def digits (S : Finset A) (f : A → Address d) (T : ℝ) (i : Fin d) (z : Address d) :=
  (node (assigned S f T i) f i.val z).image fun a ↦ f a i

lemma digits_mem {a : A} (ha : a ∈ assigned S f T i) :
    f a i ∈ digits S f T i (history i.val (f a)) :=
  mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩

lemma few_digits (hT : 0 ≤ T) (z : Address d) (i : Fin d) :
    ((digits S f T i z).card : ℝ) ≤ T := by
  classical
  let V := digits S f T i z
  let P := node S f i.val z
  let Q (t : ℤ) := P.filter fun a ↦ f a i = t
  rcases V.eq_empty_or_nonempty with he|hV
  · change (V.card : ℝ) ≤ T
    simpa [he] using hT
  have hl (t) (ht : t ∈ V) : (P.card : ℝ) < T * (Q t).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hg,hz⟩ := mem_filter.mp ha
    have hh := (mem_filter.mp hg).2
    rw [hz] at hh
    apply lt_of_lt_of_le hh
    apply mul_le_mul_of_nonneg_left _ hT
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro b hb
    obtain ⟨hb',hd⟩ := mem_filter.mp hb
    have ht' : f b i = f a i := by simpa [history] using congrFun hd i
    have hp : history i.val (f b) = history i.val (f a) := by
      funext j
      by_cases hj : j.val < i.val
      · have h' : j.val < i.val + 1 := by omega
        simpa [history,hj,h'] using congrFun hd j
      simp [history,hj]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hp.trans hz⟩,ht'⟩
  have hx : (↑V : Set ℤ).PairwiseDisjoint Q := by
    intro x _ y _ h
    apply Finset.disjoint_left.mpr
    intro a h₁ h₂
    exact h (((mem_filter.mp h₁).2).symm.trans (mem_filter.mp h₂).2)
  have hb : ∑ t ∈ V, (Q t).card ≤ P.card := by
    rw [← card_biUnion hx]
    refine card_le_card ?_
    intro a ha
    obtain ⟨_,_,he⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp he).1
  have hsum := sum_lt_sum_of_nonempty hV hl
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum] at hsum
  have hs := hsum.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hT)
  exact (lt_of_mul_lt_mul_right hs (Nat.cast_nonneg _)).le

end Digits

section Line

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

variable {W : ℝ} {u : A → Block d} {z : Block d}

/-- One set of preceding digits works for a whole tube. -/
theorem history_list (hW : 0 ≤ W) (z : Block d) (i : Fin d) :
    ∃ Q : Finset (Address d), (Q.card : ℝ) ≤ (2*W+5)^d ∧
      ∀ x : Block d, (∀ j, j < i → |x j - z j| ≤ W) →
        history i.val (index 1 x) ∈ Q := by
  obtain ⟨V,hv,h⟩ := rectangle (fun _ : Fin d ↦ W+1) (fun _ ↦ by linarith)
  let a := history i.val (index 1 z)
  refine ⟨V.image (fun y ↦ y + a),?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    apply hv.trans_eq
    rw [prod_const,card_univ,Fintype.card_fin]
    congr 1
    ring
  intro x hx
  refine mem_image.mpr ⟨history i.val (index 1 x) - a,h _ ?_,sub_add_cancel _ _⟩
  intro j
  by_cases hj : j.val < i.val
  · have ht := abs_le.mp (hx j hj)
    simp only [a,Pi.sub_apply,history,if_pos hj,FirstCut.index,div_one,Int.cast_sub]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x j),Int.floor_le (z j),
      Int.lt_floor_add_one (x j),Int.lt_floor_add_one (z j)]
  simp only [a,Pi.sub_apply,history,if_neg hj,sub_self,Int.cast_zero,abs_zero]
  linarith

lemma longitudinal {x z s : ℝ} (h : |x-(z+s)| ≤ W) :
    |s - ((⌊x / 1⌋ : ℝ)-z)| ≤ W+1 := by
  rw [div_one,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

/-- Cover a set of scalar displacements by at most N intervals of
radius r. The centres can depend on the whole line. -/
def Intervals (D : Set ℝ) (N r : ℝ) : Prop :=
  ∃ V : Finset ℝ, (V.card : ℝ) ≤ N ∧ ∀ s ∈ D, ∃ c ∈ V, |s-c| ≤ r

theorem Intervals.mono {D E : Set ℝ} {N r : ℝ} (h : Intervals D N r)
    (he : E ⊆ D) : Intervals E N r := by
  obtain ⟨V,hv,h⟩ := h
  exact ⟨V,hv,fun s hs ↦ h s (he hs)⟩

end Line

section Trace

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

variable {W : ℝ} {u : A → Block d} {z : Block d}
    {i : Fin d} {D : Set ℝ}

/-- A prefix condition and a scalar speed suffice. The remaining
digits are unrestricted. -/
theorem line_cover (hW : 0 ≤ W) (hT : 0 ≤ T)
    (h : ∀ s ∈ D, ∃ a ∈ assigned S (index 1 ∘ u) T i,
      (∀ j, j < i → |u a j - z j| ≤ W) ∧ |u a i - (z i+s)| ≤ W) :
    Intervals D ((2*W+5)^d*T) (W+1) := by
  classical
  obtain ⟨Q,hQ,hq⟩ := history_list hW z i
  let f := index 1 ∘ u
  let g := digits S f T i
  let V := Q.biUnion g
  have hcount : (V.card : ℝ) ≤ (2*W+5)^d*T := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    have hd : ∀ x ∈ Q, ((g x).card : ℝ) ≤ T :=
      fun x _ ↦ few_digits hT x i
    apply le_trans (sum_le_card_nsmul _ _ T hd)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hQ hT
  refine ⟨V.image (fun t : ℤ ↦ (t:ℝ)-z i),
    (Nat.cast_le.mpr card_image_le).trans hcount,?_⟩
  intro s hs
  obtain ⟨a,ha,hb,hc⟩ := h s hs
  have he : f a i ∈ V := mem_biUnion.mpr
    ⟨_,hq (u a) hb,digits_mem ha⟩
  exact ⟨_,mem_image_of_mem _ he,longitudinal hc⟩

end Trace

end LocalTest.Masked.Directions
end
