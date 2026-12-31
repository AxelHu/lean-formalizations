import Sensitivity.Blocks

/-! # Prices for missing blocks and coarse grid lists -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Bill

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
/-- Two fibrewise lists, with the full list paid only on the
exceptional set. The lists need no measurable selection. -/
theorem pay_rare {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} {d : Ω → ℕ} {y : Ω → Y} {b K q : ℝ}
    (hb : 0 ≤ b) (hk : 0 ≤ K) (hS : MeasurableSet S)
    (a : Short S d y b) (z : Short univ d y K)
    (hq : b+2 + μ.real Sᶜ * K ≤ q) :
    ListCost.Small μ y d q := by
  refine pay hb hk (le_refl 0) hS MeasurableSet.empty
    (ae_of_all _ fun _ => mem_univ _) MeasurableSet.univ ?_ (by simpa using hq)
  intro x i
  obtain ⟨F,hF,hf⟩ := a x
  obtain ⟨Z,hZ,hz⟩ := z x
  obtain ⟨W,hW,hw⟩ := three i F Z ∅
  refine ⟨W,hW,?_⟩
  intro w hu hy ht
  have hl := fee_low (S := S) (B := ∅) hb hk (le_refl 0) w
  by_cases hs : w ∈ S
  · exact hw _ b (hl.1.trans ht.le) (Or.inl ⟨hf _ hs hy,hF⟩)
  exact hw _ K ((hl.2.1 hs).trans ht.le) (Or.inr (Or.inl ⟨hz _ hu hy,hZ⟩))

theorem image_list {Ω Y A : Type*} [Fintype A] {S : Set Ω} {d : Ω → ℕ} {y : Ω → Y}
    {b : ℝ} (hc : (Fintype.card A : ℝ) ≤ exp b)
    (h : ∀ z : Y, ∃ f : A → ℕ, ∀ w ∈ S, y w = z → ∃ a, f a = d w) :
    Short S d y b := by
  intro z
  obtain ⟨f,hf⟩ := h z
  refine ⟨Finset.univ.image f,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr Finset.card_image_le) (by simpa using hc)
  intro w hw hy
  obtain ⟨a,ha⟩ := hf w hw hy
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩

theorem alphabet {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {q : ℝ}
    (h : (Fintype.card B : ℝ) ≤ exp q) :
    (Fintype.card (A → B) : ℝ) ≤ exp (Fintype.card A*q) := by
  rw [Fintype.card_fun,Nat.cast_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

end Bill

section Price

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
/-- The same completion cost per letter works for every masked
prefix and for every missing block of that prefix. -/
structure Price (E : Set A) (H : ℝ) : Prop where
  finite : E.Finite
  cost : 0 ≤ H
  bound : (Nat.card E : ℝ) ≤ exp H

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem prices (hf : E.Finite) : ∃ H, Price E H := by
  exact ⟨Nat.card E,hf,Nat.cast_nonneg _,by linarith [add_one_le_exp (Nat.card E)]⟩

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem Price.count (h : Price E H) (n : ℕ) [Fintype E] :
    (Fintype.card (Fin n → E) : ℝ) ≤ exp (n*H) := by
  simpa only [Fintype.card_fin] using
    (alphabet (A := Fin n) (B := E) (q := H) (by simpa [Nat.card_eq_fintype_card] using h.bound))

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem Price.whole (h : Price E H) (hx : x ∈ E) (f : (Fin n → A) → ℕ) :
    Short univ (f ∘ takeWord n) (maskWord (blank E x) n) (n*H) := by
  haveI := h.finite.fintype
  apply image_list (h.count n)
  intro z
  refine ⟨fun a => f (fill x a z),?_⟩
  intro w _ hw
  obtain ⟨u,hu⟩ := filled hx (takeWord n w)
  subst z
  exact ⟨u,congrArg f hu⟩

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem Price.part (h : Price E H) (hx : x ∈ E) (f : (Fin n → A) → ℕ)
    (hk : i+k ≤ n) :
    Short univ (f ∘ takeWord n) (hole (blank E x) n i k) (k*H) := by
  haveI := h.finite.fintype
  apply image_list (h.count k)
  rintro ⟨⟨z,u⟩,v⟩
  let read : Fin k → A := fun j => z ⟨j.val+i,by omega⟩
  refine ⟨fun a => f (takeWord n (Probe.joinAt (i+k)
    (weld i k (u,fill x a read),v))),?_⟩
  intro w _ hw
  obtain ⟨a,ha⟩ := filled hx (block i k w)
  refine ⟨a,?_⟩
  unfold hole ahead at hw
  rcases Prod.mk.inj hw with ⟨he,rfl⟩
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  dsimp only [read,Function.comp_apply]
  change f (takeWord n (Probe.joinAt (i+k)
    (weld i k (takeWord i w,fill x a (blank E x ∘ block i k w)),tailSeq (i+k) w))) = _
  rw [ha,weld_read]
  have hh : Probe.joinAt (i+k) (takeWord (i+k) w,tailSeq (i+k) w) = w := by
    funext j
    simp only [Probe.joinAt,glueMarks]
    split
    · rfl
    next h' =>
      change w (j-(i+k)+(i+k)) = w j
      rw [Nat.sub_add_cancel (le_of_not_gt h')]
  rw [hh]

end Price

section Grid

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
def grid {I : Type*} (R : ℝ) (z : I → ℝ) (i : I) : ℤ := ⌊z i / R⌋

theorem three_cells {u v R : ℝ} (hR : 0 < R) (h : |u-v| ≤ R) :
    ∃ j : Fin 3, ⌊v/R⌋ + (j.val : ℤ) - 1 = ⌊u/R⌋ := by
  have hm : ⌊u/R⌋ ≤ ⌊v/R⌋ + 1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    rw [← sub_le_iff_le_add',← sub_div,div_le_one hR]
    exact (abs_le.mp h).2
  have hn : ⌊v/R⌋ ≤ ⌊u/R⌋ + 1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    rw [← sub_le_iff_le_add',← sub_div,div_le_one hR]
    linarith [(abs_le.mp h).1]
  exact ⟨⟨(⌊u/R⌋ - ⌊v/R⌋ + 1).toNat,by omega⟩,by dsimp; omega⟩

theorem grid_list {I Ω Y : Type*} [Fintype I] {R : ℝ} {S : Set Ω}
    {c : Ω → Y} {z : Ω → I → ℝ} (e : (I → ℤ) → ℕ) (hR : 0 < R)
    (h : ∀ y, ∃ a : I → ℝ, ∀ w ∈ S, c w = y → ∀ i, |z w i-a i| ≤ R) :
    Short S (fun w => e (grid R (z w))) c (Fintype.card I * log 3) := by
  classical
  refine image_list (alphabet (A := I) (B := Fin 3) (q := log 3) ?_) ?_
  · rw [exp_log (by norm_num),Fintype.card_fin]
    norm_num
  intro y
  obtain ⟨a,ha⟩ := h y
  refine ⟨fun b => e (fun i => grid R a i + ((b i).val : ℤ)-1),?_⟩
  intro w hw hy
  choose b hb using fun i => three_cells hR (ha w hw hy i)
  exact ⟨b,congrArg e (funext hb)⟩

theorem Short.side {Ω X Y : Type*} {S : Set Ω} {d : Ω → ℕ} {a : Ω → X} {b : Ω → Y}
    {K : ℝ} (h : Short S d a K) (f : Y → X) (hf : ∀ w, f (b w) = a w) :
    Short S d b K := by
  intro y
  obtain ⟨F,hF,hh⟩ := h (f y)
  exact ⟨F,hF,fun w hw hy => hh w hw (by rw [← hy,hf])⟩

end Grid

section Omit

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {I : Type*} [Fintype I] {Z : ∀ n, (Fin n → A) → I → ℝ}
    {R σ : ℝ} {m : ℕ} {e : (I → ℤ) → ℕ}
/-- Outside one missing block of bounded length, the remaining
letters predict the statistic to a tight error. A separate event is
allowed for each location. The actual predictor need not be measurable. -/
def Omit (p : Measure A) [IsProbabilityMeasure p]
    (Z : ∀ n, (Fin n → A) → I → ℝ) (m : ℕ) (R σ : ℝ) : Prop :=
  ∀ n i k : ℕ, i+k ≤ n → k ≤ m →
    ∃ S : Set (ℕ → A), MeasurableSet S ∧ (iid p).real Sᶜ ≤ σ ∧
      ∀ (u : Fin i → A) (v : ℕ → A), ∃ a : I → ℝ,
        ∀ w ∈ S, takeWord i w = u → tailSeq (i+k) w = v →
          ∀ j, |Z n (takeWord n w) j - a j| ≤ R

def Stable (p : Measure A) [IsProbabilityMeasure p]
    (Z : ∀ n, (Fin n → A) → I → ℝ) : Prop :=
  ∀ (m : ℕ) (σ : ℝ), 0 < σ → ∃ R : ℝ, 1 ≤ R ∧ Omit p Z m R σ

def toll (I : Type*) [Fintype I] (H σ : ℝ) (m : ℕ) :=
  2 * (Fintype.card I * log 3 + 2 + σ * (m*H)) + ListCost.overhead 1

theorem Omit.one (h : Omit p Z m R σ) (hR : 0 < R) (hσ : 0 ≤ σ)
    (hH : Price E H) (hx : x ∈ E)
    (hf : Measurable (e ∘ grid R ∘ Z n)) (hi : i+k ≤ n) (hk : k ≤ m) :
    entropy (iid p) (hole (blank E x) n i k) ((e ∘ grid R ∘ Z n) ∘ takeWord n)
      ≤ ENNReal.ofReal (toll I H σ m) := by
  obtain ⟨S,hS,hs,ha⟩ := h n i k hi hk
  have hz := hH.part hx (e ∘ grid R ∘ Z n) hi
  have hw : Short S ((e ∘ grid R ∘ Z n) ∘ takeWord n)
      (hole (blank E x) n i k) (Fintype.card I * log 3) := by
    refine grid_list (z := Z n ∘ takeWord n) e hR ?_
    rintro ⟨⟨_,u⟩,v⟩
    obtain ⟨a,h'⟩ := ha u v
    refine ⟨a,?_⟩
    intro w hs' hw
    obtain ⟨he,hv⟩ := Prod.mk.inj hw
    exact h' w hs' (Prod.mk.inj he).2 hv
  have h₀ : 0 ≤ log 3 := log_nonneg (by norm_num)
  have h₁ := hH.cost
  apply ListCost.Small.upper (hole_meas (measurable_blank hH.finite _) _ _ _)
    (hf.comp (measurable_takeWord n))
    (q := Fintype.card I * log 3 + 2 + σ * (m*H)) (by positivity)
  refine pay_rare (by positivity) (by positivity) hS hw hz ?_
  exact add_le_add_right (mul_le_mul hs (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk) h₁) (by positivity) hσ) _

end Omit

end LocalTest.Masked.Sensitivity
end
