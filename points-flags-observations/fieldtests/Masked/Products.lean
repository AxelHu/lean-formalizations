import Mathlib.Data.Matrix.Mul
import Masked.Charts

/-! # A common set of matrix monomials for all compatible words -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Linear

open Finset
open scoped Classical
namespace Scale
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → ℝ} {H K : ℕ} {x : ℝ}

theorem Span.mono (h : Span v H x) (he : H ≤ K) : Span v K x := by
  obtain ⟨f,hf,heq⟩ := h
  exact ⟨f,fun i => (hf i).trans (by exact_mod_cast he),heq⟩

theorem Span.zero : Span v H 0 := ⟨fun _ => 0,by simp,by simp⟩

theorem Span.neg (h : Span v H x) : Span v H (-x) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨fun j => -f j,fun j => by rw [abs_neg]; exact hf j,by simp [e]⟩

theorem Span.abs (h : Span v H x) : Span v H |x| := by
  rcases le_total 0 x with hp|hp
  · rwa [abs_of_nonneg hp]
  rw [abs_of_nonpos hp]
  exact h.neg

theorem Span.unit {W : Finset ℝ} (hx : x ∈ W) : Span (fun y : ↥W => y.val) 1 x := by
  let a : ↥W := ⟨x,hx⟩
  refine ⟨fun j => if j = a then 1 else 0,?_,?_⟩
  · intro j
    by_cases e : j = a <;> simp [e]
  simp [ite_mul,a]

theorem Span.sum {g : κ → ℝ} (hg : ∀ i, Span v H (g i)) :
    Span v (Fintype.card κ * H) (∑ i, g i) := by
  unfold Span at hg
  choose f hf he using hg
  refine ⟨fun j => ∑ i, f i j,fun j => ?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa only [card_univ,nsmul_eq_mul,Nat.cast_mul] using
      sum_le_card_nsmul univ (fun i => |f i j|) (H:ℤ) (fun i _ => hf i j)
  simp only [Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => he i

end Scale

end Linear

section Expand

open Finset
open scoped Classical
namespace Scale

variable {I A : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (T : A → Matrix I I ℝ) {W : Finset ℝ}

/-- Expand one entry by induction. A path starting with a zero
factor is allowed. Different paths need not give different values. -/
theorem expand (w : Fin n → A) (z : ℝ) (i j : I)
    (hw : ∀ f : Fin n → I × I, z * ∏ t, T (w t) (f t).1 (f t).2 ∈ W) :
    Span (fun u : ↥W => u.val) (Fintype.card I ^ n) (z * position T w i j) := by
  induction n generalizing z i with
  | zero =>
    have h := hw Fin.elim0
    rw [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at h
    change Span _ _ (z * (1 : Matrix I I ℝ) i j)
    rw [pow_zero,Matrix.one_apply]
    split
    · simpa only [mul_one] using Span.unit h
    rw [mul_zero]
    exact Span.zero
  | succ n ih =>
    rw [position_step,Matrix.mul_apply,mul_sum,pow_succ']
    apply Span.sum
    intro b
    rw [← mul_assoc]
    refine ih (fun t => w t.succ) _ b ?_
    intro f
    have hp := hw (Fin.cons (α := fun _ => I × I) (i,b) f)
    rw [Fin.prod_univ_succ] at hp
    simp only [Fin.cons_zero,Fin.cons_succ,← mul_assoc] at hp
    exact hp

theorem with_reference (w : Fin n → A) (R : Matrix I I ℝ) (i j : I)
    (hw : ∀ (a b : I) (f : Fin n → I × I), R a b * ∏ t, T (w t) (f t).1 (f t).2 ∈ W) :
    Span (fun u : ↥W => u.val) (Fintype.card I ^ (n+1)) ((R * position T w) i j) := by
  rw [Matrix.mul_apply,pow_succ']
  exact Span.sum fun b => expand T w (R i b) b j (hw i b)

end Scale

end Expand

section Powers

open Finset
open scoped Classical
namespace Scale

def monomials (V : Finset ℝ) (n : ℕ) : Finset ℝ :=
  univ.image (fun e : ↥V → Fin (n+1) => ∏ j : ↥V, j.val ^ (e j).val)

theorem monomials_card (V : Finset ℝ) (n : ℕ) :
    (monomials V n).card ≤ (n+1)^V.card := by
  unfold monomials
  apply card_image_le.trans
  simp

theorem monomials_mem {n : ℕ} {V : Finset ℝ} (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i ∈ s, f i ∈ V) : ∏ i ∈ s, f i ∈ monomials V n := by
  let count := fun y : ℝ => (s.filter fun i => f i = y).card
  have h (y) : count y ≤ n := by
    apply (card_filter_le _ _).trans
    simpa using (card_le_univ s)
  let e : ↥V → Fin (n+1) := fun j => ⟨count j.val,Nat.lt_succ_of_le (h _)⟩
  refine mem_image.mpr ⟨e,mem_univ _,?_⟩
  have hp := prod_fiberwise_of_maps_to' (s := s) (t := V) (g := f) hf id
  simp only [id_eq,prod_const] at hp
  change (∏ j : ↥V, j.val ^ count j.val) = _
  rw [← prod_subtype V (p := fun j => j ∈ V) (fun _ => Iff.rfl) (fun j => j ^ count j)]
  exact hp

end Scale

end Powers

section Values

open Finset ExactA.Strict
open scoped Classical
namespace Scale

variable {A M D I : Type*} [Fintype I] {n : ℕ}
    (T : A → Matrix I I ℝ) (R : Matrix I I ℝ)
    (F : Set A) (b : Bundle A M D n)

def entries (T : A → Matrix I I ℝ) (V : Finset A) : Finset ℝ :=
  (V ×ˢ (univ : Finset (I × I))).image fun z => T z.1 z.2.1 z.2.2

def places (F : Set A) (b : Bundle A M D n) : Finset (Fin n) :=
  univ.filter fun i => b.2.1 i ∉ F

theorem places_count : (places F b).card = exceptions F b := by
  simp only [places,card_filter,exceptions,outside]
  exact sum_congr rfl fun i _ => by by_cases e : b.2.1 i ∈ F <;> simp [e]

def values (V : Finset ℝ) : Finset ℝ :=
  univ.image fun z : (I × I) × (↥(places F b) → I × I) × ↥(monomials V n) =>
    R z.1.1 z.1.2 *
      (z.2.2.val * ∏ i : ↥(places F b), T (b.2.1 i.val) (z.2.1 i).1 (z.2.1 i).2)

theorem values_card (V : Finset ℝ) :
    (values T R F b V).card ≤ width V.card (Fintype.card (I × I)) n (exceptions F b) := by
  unfold values
  apply card_image_le.trans
  simp only [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,places_count,width]
  rw [pow_succ]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (monomials_card V n)))
  exact le_of_eq (by ring)

variable {F} {b} {E : Set A} {x : A} {w : Fin n → A}

theorem frequent (hs : E ⊆ F) (hx : x ∈ E) (he : blank E x ∘ w = b.2.1)
    (i : Fin n) : b.2.1 i ∈ F ↔ w i ∈ F := by
  rw [← he,Function.comp_apply]
  by_cases hi : w i ∈ E
  · simp [blank,hi,hs hi,hs hx]
  simp [blank,hi]

theorem fixed_outside (hs : E ⊆ F) (hx : x ∈ E) (he : blank E x ∘ w = b.2.1)
    {i : Fin n} (hi : b.2.1 i ∉ F) : b.2.1 i = w i := by
  have h : w i ∉ E := fun hu => hi ((frequent hs hx he i).mpr (hs hu))
  rw [← he,Function.comp_apply]
  simp [blank,h]

end Scale

end Values

section Word

open Finset ExactA.Strict
open scoped Classical
namespace Scale

variable {A M D I : Type*} [Fintype I] {n : ℕ}
    (T : A → Matrix I I ℝ) (R : Matrix I I ℝ)
    {E F : Set A} {x : A} {b : Bundle A M D n} {w : Fin n → A}

/-- Every path monomial belongs to one finite set, common to every
realisation of the mask. Core factors commute. Factors outside the
core are indexed by their revealed positions. -/
theorem values_mem (hf : F.Finite) (hs : E ⊆ F) (hx : x ∈ E) (he : blank E x ∘ w = b.2.1)
    (a c : I) (f : Fin n → I × I) :
    R a c * ∏ t, T (w t) (f t).1 (f t).2 ∈ values T R F b (entries T hf.toFinset) := by
  let s := univ.filter fun i => b.2.1 i ∈ F
  let g := fun i => T (w i) (f i).1 (f i).2
  have hg (i) (hi : i ∈ s) : g i ∈ entries T hf.toFinset := by
    have hw := (frequent hs hx he i).mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(w i,f i),mem_product.mpr ⟨hf.mem_toFinset.mpr hw,mem_univ _⟩,rfl⟩
  let m : ↥(monomials (entries T hf.toFinset) n) := ⟨∏ i ∈ s, g i,monomials_mem s g hg⟩
  refine mem_image.mpr ⟨((a,c),(fun i => f i.val),m),mem_univ _,?_⟩
  have hr : (∏ i : ↥(places F b), T (b.2.1 i.val) (f i.val).1 (f i.val).2) =
      ∏ i ∈ places F b, g i := by
    rw [prod_subtype (places F b) (p := fun i => i ∈ places F b) (fun _ => Iff.rfl)]
    refine prod_congr rfl fun i _ => ?_
    rw [fixed_outside hs hx he (mem_filter.mp i.property).2]
  change R a c * (m.val * _) = R a c * ∏ i, g i
  rw [hr]
  exact congrArg (R a c * ·) (prod_filter_mul_prod_filter_not univ (fun i => b.2.1 i ∈ F) g)

variable [DecidableEq I]

theorem entry (hf : F.Finite) (hs : E ⊆ F) (hx : x ∈ E) (he : blank E x ∘ w = b.2.1)
    (i j : I) :
    Span (fun z : ↥(values T R F b (entries T hf.toFinset)) => z.val)
      (Fintype.card I ^ (n+1)) ((R * position T w) i j) :=
  with_reference T w R i j (values_mem T R hf hs hx he)

end Scale

end Word

end LocalTest.Masked
end
