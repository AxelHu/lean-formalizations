import Ranks.Marks

/-! # A uniform bound from the nominal query -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Cap

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

/-- The cap can be read from the nominal experiment alone when zero
components stay zero. No positive lower bound on new costs is needed. -/
def Enough (L x y : ℝ) := x = 0 ∧ y = 0 ∨ 1 ≤ L*x

structure Cap (L : ℝ) (C C' : Costs V) : Prop where
  nn : 0 ≤ L
  first : ∀ i, Enough L (C.first i) (C'.first i)
  second : ∀ i, Enough L (C.second i) (C'.second i)

def bill (C : Costs V) (X : Allowance) (A B : ℝ) (S : Finset V) :=
  X.spend A B + gain (C.quote A B) 1 S

def keep (C : Costs V) (a b : ℝ) (S : Finset V) :=
  S.filter fun i ↦ C.quote a b i < 1

lemma small_bill (C : Costs V) (X : Allowance) (a b : ℝ) (S : Finset V) :
    bill C X a b S ≤ bill C X a b (keep C a b S) := by
  have hk : keep C a b S ⊆ S := filter_subset _ _
  have h : (∑ i ∈ S \ keep C a b S, (1-C.quote a b i)) ≤ 0 := by
    refine sum_nonpos fun i hi ↦ sub_nonpos.mpr (le_of_not_gt ?_)
    exact fun ht ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ht⟩)
  rw [sum_sdiff_eq_sub hk] at h
  exact add_le_add_right (sub_nonpos.mp h) _

lemma Enough.uncut {x y : ℝ} (h : Enough L x y) (hp : min A L * x < 1) :
    min A L * x = A*x ∧ min A L * y = A*y := by
  rcases le_total A L with ha|ha
  · rw [min_eq_left ha]
    exact ⟨rfl,rfl⟩
  rw [min_eq_right ha] at hp ⊢
  rcases h with ⟨rfl,rfl⟩|h
  · simp
  exact (not_lt_of_ge h hp).elim

theorem Cap.agree (h : Cap L C C') (hA : 0 ≤ A) (hB : A ≤ B)
    (hi : T ⊆ keep C (min A L) (min B L) S) :
    gain (C.quote (min A L) (min B L)) 1 T = gain (C.quote A B) 1 T ∧
    gain (C'.quote (min A L) (min B L)) 1 T = gain (C'.quote A B) 1 T := by
  have he (i : V) (ht : i ∈ T) :
      C.quote (min A L) (min B L) i = C.quote A B i ∧
      C'.quote (min A L) (min B L) i = C'.quote A B i := by
    have hp := (mem_filter.mp (hi ht)).2
    have h₁ := mul_nonneg (le_min hA h.nn) (C.left i)
    have h₂ := mul_nonneg (le_min (hA.trans hB) h.nn) (C.right i)
    unfold Costs.quote at hp ⊢
    obtain ⟨ha,ha'⟩ := (h.first i).uncut (A := A) (by linarith)
    obtain ⟨hb,hb'⟩ := (h.second i).uncut (A := B) (by linarith)
    exact ⟨by rw [ha,hb],by rw [ha',hb']⟩
  constructor
  · exact sum_congr rfl fun i hi ↦ by rw [(he i hi).1]
  · exact sum_congr rfl fun i hi ↦ by rw [(he i hi).2]

lemma spend_capped (X : Allowance) (A B L : ℝ) :
    X.spend (min A L) (min B L) ≤ X.spend A B :=
  add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) X.left)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) X.right)

end Cap

section Change

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

def leftover (p : V → ℝ) (x : ℝ) (S : Finset V) := x - ∑ i ∈ S, p i

def allCost (C : Costs V) (i : V) := C.first i + C.second i
def funds (X : Allowance) := X.point + X.flag

theorem bill_identity (C : Costs V) (X : Allowance) (a b : ℝ) (S : Finset V) :
    bill C X a b S = S.card + a * leftover (allCost C) (funds X) S +
      (b-a) * leftover C.second X.flag S := by
  simp only [bill,Allowance.spend,gain,Costs.quote,leftover,allCost,funds,sum_sub_distrib,
    sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  ring

/-- Changes of unused total and flag budgets. The same subset must be
used in both experiments. -/
structure Change (C C' : Costs V) (X X' : Allowance) (ε : ℝ) : Prop where
  nn : 0 ≤ ε
  flag : ∀ S, |leftover C'.second X'.flag S - leftover C.second X.flag S| ≤ ε
  joint : ∀ S, |leftover (allCost C') (funds X') S - leftover (allCost C) (funds X) S| ≤ ε

lemma Change.flip (h : Change C C' X X' ε) : Change C' C X' X ε where
  nn := h.nn
  flag S := by rw [abs_sub_comm]; exact h.flag S
  joint S := by rw [abs_sub_comm]; exact h.joint S

lemma Change.step (h : Change C C' X X' ε) (ha : 0 ≤ a) (hb : a ≤ b) (hl : b ≤ L)
    (S : Finset V) :
    bill C' X' a b S ≤ bill C X a b S + L*ε := by
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp (h.joint S)).2 ha
  have hf := mul_le_mul_of_nonneg_left (abs_le.mp (h.flag S)).2 (sub_nonneg.mpr hb)
  rw [bill_identity,bill_identity]
  linarith only [ht,hf,mul_le_mul_of_nonneg_right hl h.nn]

theorem Cap.pair (h : Cap L C C') (hs : Change C C' X X' ε)
    (ha : 0 ≤ A) (hb : A ≤ B) (S : Finset V) :
    ∃ T ⊆ S, bill C' X' (min A L) (min B L) S ≤ bill C X A B T + L*ε ∧
      bill C X (min A L) (min B L) S ≤ bill C' X' A B T + L*ε := by
  let T := keep C (min A L) (min B L) S
  have hu := le_min ha h.nn
  have hv : min A L ≤ min B L := min_le_min_right _ hb
  have hw : min B L ≤ L := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := h.agree ha hb (S := S) (Finset.Subset.refl T)
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · refine (hs.step hu hv hw S).trans (add_le_add_left
      ((small_bill C X _ _ _).trans ?_) _)
    change bill C X (min A L) (min B L) T ≤ bill C X A B T
    unfold bill
    rw [h₁]
    exact add_le_add_left (spend_capped X A B L) _
  · refine (small_bill C X _ _ _).trans ((hs.flip.step hu hv hw T).trans
      (add_le_add_left ?_ _))
    unfold bill
    rw [h₂]
    exact add_le_add_left (spend_capped X' A B L) _

end Change

section Perturb

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

variable [Fintype V]

theorem perturb [DecidableEq V] (hr : RankLaw r) (h : Cap L C C') (hs : Change C C' X X' ε) :
    |value C' (Free r) X' - value C (Free r) X| ≤ L*ε := by
  have h₀ : Free r ∅ := Nat.eq_zero_of_le_zero (hr.bound ∅)
  have h₁ : value C' (Free r) X' - L*ε ≤ value C (Free r) X := by
    apply offer_lower
    rintro t ⟨A,B,ha,hb,ht⟩
    apply sub_le_iff_le_add.mpr
    refine offer_upper _ _ h₀ ⟨min A L,min B L,le_min ha h.nn,min_le_min_right _ hb,?_⟩
    intro S hS
    obtain ⟨T,hT,hf,_⟩ := h.pair hs ha hb S
    exact hf.trans (add_le_add_left (ht T (hr.subset hT hS)) _)
  have h₂ : value C (Free r) X - L*ε ≤ value C' (Free r) X' := by
    apply offer_lower
    rintro t ⟨A,B,ha,hb,ht⟩
    apply sub_le_iff_le_add.mpr
    refine offer_upper _ _ h₀ ⟨min A L,min B L,le_min ha h.nn,min_le_min_right _ hb,?_⟩
    intro S hS
    obtain ⟨T,hT,_,hf⟩ := h.pair hs ha hb S
    exact hf.trans (add_le_add_left (ht T (hr.subset hT hS)) _)
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem chart_error {d k : ℕ} {F : Mat d → Fin k → ℝ}
    {U : Set (Col d → ℝ)} {s s' : Spectrum d}
    (hu : Domain U) (hf : onChart F U) (h : Cap L s.cost s'.cost)
    (hs : Change s.cost s'.cost X X' ε) :
    |reading F U s' X' - reading F U s X| ≤ L*ε := by
  obtain ⟨hr,he⟩ := local_law hu hf
  rw [reading,reading,← he]
  exact perturb hr h hs

end Perturb

end Readings
end
