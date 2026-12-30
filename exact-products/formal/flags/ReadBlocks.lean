import TranslationRead
import BlockEntropy

/-!
A quantitative form of the block reading estimate, with one test
for the linear map and another for the translation. Failure costs
are averaged before any side information is supplied.
-/

noncomputable section
namespace FlagRecovery.Block
open Finset PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open scoped Classical

variable {Ω K G L I V E : Type*} [Fintype Ω] [Group G] [MeasurableSpace V] [MetricSpace E]
  {s : Places G I V} {r : Places.Branch s E}

/-- Data of one occurrence. 'suffix' is everything after the
connector and guard. The cost and contraction tests are needed
only for two successful occurrences. -/
structure Occurrence (r : Places.Branch s E) (linear : G → L)
    (key : Ω → K) (letter : Ω → G) (bad : Ω → Bool) where
  b : Ω → G
  suffix : Ω → G
  k : ℝ
  gap : ℝ
  c : ℝ
  kp : 0 ≤ k
  long : (k+1) * (1 + (s.degree+2)*(s.base+c+c)) < gap
  detect : ∀ a u, linear a = linear u → a ≠ u → Nonempty (Places.Entry r (a⁻¹*u) k)
  paid : ∀ x, bad x = false → s.cost (letter x) (b x * suffix x) ≤ c
  known : ∀ x y, key x = key y → bad x = false → bad y = false →
    b x = b y ∧ letter x * b x * suffix x = letter y * b y * suffix y
  guard : ∀ x y, key x = key y → bad x = false → bad y = false →
    Places.Guard r (b x) (suffix x) (suffix y) gap

variable {key : Ω → K} {letter : Ω → G} {bad : Ω → Bool} {linear : G → L}

omit [Fintype Ω] in
theorem Occurrence.recover (d : Occurrence r linear key letter bad) {x y : Ω}
    (agree : key x = key y) (lin : linear (letter x) = linear (letter y))
    (gx : bad x = false) (gy : bad y = false) : letter x = letter y := by
  obtain ⟨eb,h⟩ := d.known x y agree gx gy
  have second := d.paid y gy
  rw [← eb] at h second
  exact Places.read_translation r d.detect lin h (d.guard x y agree gx gy)
    d.kp (d.paid x gx) second d.long

omit [Group G] in
theorem from_list {a : G} {x : Ω} (mem : a ∈ candidates key letter x) :
    ∃ y, key y = key x ∧ letter y = a := by
  obtain ⟨y,hy,e⟩ := mem_image.mp mem
  exact ⟨y,(mem_filter.mp hy).2,e⟩

theorem list_cap {A : Type*} (k : Ω → K) (u : Ω → A) (x : Ω) :
    (candidates k u x).card ≤ (univ.image u).card := by
  apply card_le_card
  intro a h
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_univ y)

def chance (μ : Law Ω) (bad : Ω → Bool) :=
  mean μ fun x => if bad x then 1 else 0

theorem Occurrence.fee (d : Occurrence r linear key letter bad)
    (μ : Law Ω) (price : ℝ)
    (count : ((univ.image letter).card : ℝ) ≤ Real.exp price) :
    CE μ (finer key (linear ∘ letter)) letter ≤ Real.log 2 + price * chance μ bad := by
  let k := finer key (linear ∘ letter)
  have small : ∀ x, bad x = false →
      ((candidates (finer k bad) letter x).card : ℝ) ≤ Real.exp 0 := by
    intro x good
    have sub : candidates (finer k bad) letter x ⊆ {letter x} := by
      intro a ha
      obtain ⟨y,mem,rfl⟩ := from_list ha
      have e := Prod.mk.inj mem
      have h := Prod.mk.inj e.1
      exact mem_singleton.mpr (d.recover h.1 h.2 (e.2.trans good) good)
    rw [Real.exp_zero]
    exact_mod_cast (card_le_card sub).trans_eq (card_singleton _)
  have all : ∀ x, ((candidates (finer k bad) letter x).card : ℝ) ≤ Real.exp (0+price) := by
    intro x
    rw [zero_add]
    exact le_trans (Nat.cast_le.mpr (list_cap _ _ _)) count
  simpa only [zero_add,add_zero,chance] using fallback μ k letter bad small all

variable (μ : Law Ω) (side : Ω → K) (product : Ω → G) (f : ℕ → Ω → G)

theorem read_blocks (linear : G → L) (n : ℕ)
    (linBad affBad : ℕ → Ω → Bool) {linearCost brute : ℝ}
    (count : ∀ i ∈ range n, ((univ.image (f i)).card : ℝ) ≤ Real.exp brute)
    (good : ∀ i ∈ range n, ∀ x, linBad i x = false →
      ((candidates (finer (stage side product f i) (linBad i))
        (linear ∘ f i) x).card : ℝ) ≤ Real.exp linearCost)
    (lp : 0 ≤ linearCost)
    (test : ∀ i ∈ range n, Occurrence r linear (stage side product f i) (f i) (affBad i)) :
    CE μ side (records f n) -
      (∑ i ∈ range n, (Real.log 2 + linearCost + brute * chance μ (linBad i))) -
      (∑ i ∈ range n, (Real.log 2 + brute * chance μ (affBad i))) ≤ μ.H product := by
  refine retained μ side product f linear n ?_ (fun i hi => (test i hi).fee μ brute (count i hi))
  intro i hi
  have total : ((univ.image (linear ∘ f i)).card : ℝ) ≤ Real.exp (linearCost+brute) := by
    rw [← image_image]
    exact (Nat.cast_le.mpr card_image_le).trans
      ((count i hi).trans (Real.exp_le_exp.mpr (by linarith only [lp])))
  refine fallback μ _ _ _ (good i hi) ?_
  intro x
  exact le_trans (Nat.cast_le.mpr (list_cap _ _ _)) total

end FlagRecovery.Block
