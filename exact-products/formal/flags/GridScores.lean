import GridAllocation

/-!
Read each other prefix up to the comparison of two clocks.
Equality is included for both arrays. Endpoint losses are charged
to whole rows, without a continuity assumption on entropy.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset PadicOverlap PadicOverlap.Law DiagonalDimension

def depth (s t : ℕ → ℝ) (n : ℕ) (r : ℝ) (i : ℕ) : ℕ :=
  ((range n).filter fun j => t j ≤ s i + r).card

theorem before {s t : ℕ → ℝ} (order : Monotone t)
    {i j n : ℕ} {r : ℝ} (inside : j < n) (ok : t j ≤ s i + r) :
    j < depth s t n r i := by
  have sub : range (j+1) ⊆ (range n).filter (fun k => t k ≤ s i + r) := by
    intro k hk
    have le := Nat.le_of_lt_succ (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt inside), (order le).trans ok⟩
  simpa only [card_range,depth] using card_le_card sub

theorem depth_le {s t : ℕ → ℝ} {i n : ℕ} {r r' : ℝ} (le : r ≤ r') :
    depth s t n r i ≤ depth s t n r' i :=
  by
    unfold depth
    apply card_le_card
    intro j hj
    obtain ⟨inside,h⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨inside, h.trans (by linarith only [le])⟩

theorem synchronous {s t : ℕ → ℝ} (ms : Monotone s) (mt : Monotone t)
    (a b c d : ℕ) (r : ℝ) :
    covers a b c d (depth s t d r) (depth t s b (-r)) := by
  intro i hi j hj
  rcases le_total (t j) (s i + r) with forward | backward
  · exact Or.inl (before mt (mem_Ico.mp hj).2 forward)
  exact Or.inr (before ms (mem_Ico.mp hi).2 (by linarith only [backward]))

def score (h : Grid) (a b : ℕ) (q : ℝ) (cut : ℕ → ℕ) : ℝ :=
  q - bill h cut a b

theorem score_mono {h : Grid} (p : Positive h)
    {s t : ℕ → ℝ} {a b n : ℕ} {q r r' : ℝ} (le : r ≤ r') :
    score h a b q (depth s t n r) ≤ score h a b q (depth s t n r') :=
  sub_le_sub_left (sum_le_sum fun i _ => p.decreasing i (depth_le le)) _

theorem overhead (h : Grid) (cut : ℕ → ℕ) (a b c : ℕ) {Q : ℝ}
    (cap : ∀ i ∈ Ico a b, dx h i 0 ≤ Q) :
    lost h cut a b c ≤ ((Ico a b).filter (fun i => cut i < c)).card * Q := by
  unfold lost
  rw [← sum_filter]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := (Ico a b).filter (fun i => cut i < c))
      (fun i hi => cap i (mem_filter.mp hi).1)

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)
  (x : ℕ → Ω → X) (y : ℕ → Ω → Y)

theorem sum_scores {s t : ℕ → ℝ} (ms : Monotone s) (mt : Monotone t)
    {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) (r qx qy : ℝ) :
    let h := entropy μ key x y
    let f := depth s t d r
    let g := depth t s b (-r)
    qx + qy - (h b d - h a c) ≤
      score h a b qx f + score (flip h) c d qy g +
        lost h f a b c + lost (flip h) g c d a := by
  intro h f g
  have ny : ∀ i j, 0 ≤ dx (flip h) i j := by
    rw [show h = entropy μ key x y from rfl,flip_entropy]
    exact nonneg μ key y x
  have bound := allocate h a b c d (valid μ key x y) (nonneg μ key x y) ny ab cd f g
    (synchronous ms mt a b c d r)
  unfold score
  linarith only [bound]

end FlagRecovery.Lag
