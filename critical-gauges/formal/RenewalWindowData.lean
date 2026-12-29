import RenewalProducts
import RenewalConditioning
import RenewalPairs

/-! Conditional information about a symbol, given the product of a
finite window and the symbols preceding the symbol in that window.
No cancellation property of the actions is used. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

namespace Report

variable {Ω I J K L : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable I] [Countable J] [Countable K] [Countable L]
    {X : Report Ω I} {Y : Report Ω J} {U : Report Ω K} {V : Report Ω L}

/-- Suppose that on a full-measure set Y determines U, V determines U
and the pair (Y,V) is equivalent to X. Then the additional information
in V beyond U dominates the additional information in X beyond Y. -/
theorem compare_increments (cx : FiniteCost μ X) (cy : FiniteCost μ Y)
    (cu : FiniteCost μ U) (cv : FiniteCost μ V)
    {S : Set Ω} (full : ∀ᵐ x ∂μ, x ∈ S)
    (coarse : ∀ x ∈ S, ∀ y ∈ S, Y x = Y y → U x = U y)
    (refine : ∀ x ∈ S, ∀ y ∈ S, V x = V y → U x = U y)
    (both : ∀ x ∈ S, ∀ y ∈ S, X x = X y ↔ Y x = Y y ∧ V x = V y) :
    H μ X - H μ Y ≤ H μ V - H μ U := by
  let pick (i : J) : Ω :=
    if h : ∃ x ∈ S, Y x = i then h.choose else Classical.arbitrary Ω
  let g := U ∘ pick
  have post_eq (x : Ω) (hx : x ∈ S) : (Y.post g) x = U x := by
    have h : ∃ y ∈ S, Y y = Y x := ⟨x,hx,rfl⟩
    change U (pick (Y x)) = _
    rw [show pick (Y x) = h.choose from dif_pos h]
    exact coarse _ h.choose_spec.1 x hx h.choose_spec.2
  have a := equivalent_cost (Y := Y.post g) cu
    (full.mono fun x hx => full.mono fun y hy => by rw [post_eq x hx,post_eq y hy])
  have b := equivalent_cost (Y := (Y.post g).pair V) cv
    (full.mono fun x hx => full.mono fun y hy => by
      change V y = V x ↔ ((Y.post g) y,V y) = ((Y.post g) x,V x)
      rw [Prod.mk.injEq,post_eq x hx,post_eq y hy]
      exact ⟨fun e => ⟨refine y hy x hx e,e⟩,And.right⟩)
  have c := equivalent_cost (Y := Y.pair V) cx
    (full.mono fun x hx => full.mono fun y hy => by
      change X y = X x ↔ (Y y,V y) = (Y x,V x)
      rw [Prod.mk.injEq,both y hy x hx])
  have z := (predict_post g cy b.1).2
  rwa [a.2,b.2,c.2] at z

end Report

namespace Window

open Report
variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

/-- Both the actual product and the first i letters are disclosed. -/
def view (f : A → X → X) (i : ℕ) : Report (List A) (Positions f × List A) :=
  (readProduct f).pair (point (measurable_of_countable (List.take i)))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem view_eq (f : A → X → X) (i : ℕ) (u v : List A) :
    view f i u = view f i v ↔ branch f u = branch f v ∧ u.take i = v.take i := by
  change (readProduct f u,u.take i) = (readProduct f v,v.take i) ↔ _
  rw [Prod.mk.injEq,read_eq]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem less {i j : ℕ} (h : i ≤ j) {u v : List A} (e : view f j u = view f j v) :
    view f i u = view f i v := by
  rw [view_eq] at e ⊢
  exact ⟨e.1,by simpa only [List.take_take,min_eq_left h] using congrArg (List.take i) e.2⟩

theorem view_finite (cost : FiniteLetters p) (f : A → X → X) (n i : ℕ) :
    FiniteCost (draw p n) (view f i) :=
  (finer (Y := view f i) (draw_cost cost n).1 (ae_of_all _ fun _ =>
    ae_of_all _ fun _ h => congrArg (view f i) h)).1

/-- The index i starts at 0. This is H(Z_{i+1} | Z_1,...,Z_i,Q_n). -/
def d (p : Measure A) (f : A → X → X) (n i : ℕ) : ℝ :=
  H (draw p n) (view f (i+1)) - H (draw p n) (view f i)

theorem nonneg (cost : FiniteLetters p) (f : A → X → X) (n i : ℕ) :
    0 ≤ d p f n i :=
  sub_nonneg.mpr (finer (Y := view f i) (view_finite cost f n (i+1))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => less (Nat.le_succ _))).2

theorem chain (cost : FiniteLetters p) (f : A → X → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, d p f n i = n * letterH p - positionBits p f n := by
  have start := equivalent_cost (Y := view f 0) (position_cost cost f n).1
    (ae_of_all _ fun x => ae_of_all _ fun y => by
      rw [read_eq,view_eq]
      simp)
  have last := equivalent_cost (Y := view f n) (draw_cost cost n).1
    ((size_draw p n).mono fun x hx => (size_draw p n).mono fun y hy => by
      refine ⟨fun e => congrArg (view f n) e,fun e => ?_⟩
      have h := ((view_eq f n y x).mp e).2
      rw [List.take_of_length_le hy.le,List.take_of_length_le hx.le] at h
      exact h)
  unfold d
  rw [Finset.sum_range_sub (fun i => H (draw p n) (view f i)),last.2,
    (draw_cost cost n).2,start.2,H_product]

end Window
end Renewal
end
