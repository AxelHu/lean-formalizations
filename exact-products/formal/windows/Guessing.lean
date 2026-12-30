import ConditionalHoles

/-! ### RenewalDeficit -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {p : Measure ι} [IsProbabilityMeasure p] {E C : Set (ℕ → ι)}

/-- Propagate one deficit through a countable tree. Every event at the
bottom level has probability at most c, in its own copy of the law. -/
lemma deficit (hE : MeasurableSet E) (hp : ∀ i, 0 < p.real {i})
    (w : List ι) {c : ℝ}
    (h : ∀ v : List ι, v.length = w.length → (iid p).real (put v ⁻¹' E) ≤ c) :
    weight p w * (c - (iid p).real (put w ⁻¹' E)) ≤ c - (iid p).real E := by
  induction w generalizing E with
  | nil => exact (one_mul _).le
  | cons i w ih =>
    have sub (j : ι) : weight p w * (c - (iid p).real (put (j::w) ⁻¹' E)) ≤
        c - (iid p).real (prepend j ⁻¹' E) := by
      have m : Measurable (prepend j) := put_meas [j]
      exact ih (m hE) (fun v hv ↦ h (j::v) (congrArg Nat.succ hv))
    have s : HasSum (fun j ↦ p.real {j} * c) c := by
      have pw : HasSum (fun j ↦ p.real {j}) 1 := by
        simpa only [preimage_univ,probReal_univ,mul_one] using split_first p MeasurableSet.univ
      simpa using pw.mul_right c
    have b := s.sub (split_first p hE)
    have pos (j : ι) : 0 ≤ p.real {j} * c - p.real {j} * (iid p).real (prepend j ⁻¹' E) := by
      rw [← mul_sub]
      have ub := h (j::w) rfl
      exact mul_nonneg (hp j).le
        ((mul_nonneg (weight_pos hp w).le (sub_nonneg.mpr ub)).trans (sub j))
    have bi := b.summable.le_tsum i (fun j _ ↦ pos j)
    rw [b.tsum_eq,← mul_sub] at bi
    change p.real {i} * weight p w * (c - (iid p).real (put (i::w) ⁻¹' E)) ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sub i) (hp i).le).trans bi

lemma discount (hE : MeasurableSet E) (hp : ∀ i, 0 < p.real {i})
    (w : List ι) {c δ : ℝ} (hw : δ ≤ weight p w)
    (hc : 0 ≤ c) (hw' : (iid p).real (put w ⁻¹' E) ≤ c / 2)
    (h : ∀ v : List ι, v.length = w.length → (iid p).real (put v ⁻¹' E) ≤ c) :
    (iid p).real E ≤ (1 - δ/2) * c := by
  have e := mul_le_mul hw (show c/2 ≤ c - (iid p).real (put w ⁻¹' E) by linarith)
    (by positivity) (weight_pos hp w).le
  have g := deficit hE hp w h
  linarith

end Branch

end RenewalWindow
end

/-! ### RenewalObservation -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch

/-- A geometric observation on an iid tape. The next state need only
transport equality of the suffix observations to equality at the root. -/
structure Observation (ι X D Z : Type*) [MetricSpace X] where
  width : ℕ
  tol : ℝ
  positive : 0 < tol
  point : (ℕ → ι) → X
  view : D → (ℕ → ι) → Z
  next : D → List ι → D
  scale : ℕ → (ℕ → ι) → ℝ
  bound : ∀ n x, scale n x ≤ 1
  step : ∀ s (w : List ι), w.length = width → ∀ x y, view (next s w) x = view (next s w) y →
     view s (put w x) = view s (put w y)
  ratio : ∀ w : List ι, w.length = width → ∃ r > (0:ℝ),
    (∀ n x, scale (n+1) (put w x) = r * scale n x) ∧
    ∀ x y, dist (point (put w x)) (point (put w y)) = r * dist (point x) (point y)

variable {ι X D Z : Type*} [MetricSpace X] (O : Observation ι X D Z)

namespace Observation

def Narrow (s : D) (n : ℕ) (E : Set (ℕ → ι)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, O.view s x = O.view s y →
    dist (O.point x) (O.point y) ≤ O.tol * (O.scale n x + O.scale n y)

def Pair (s : D) (v w : List ι) : Prop :=
  v.length = O.width ∧ w.length = O.width ∧ O.next s v = O.next s w ∧
  (∀ x, O.view s (put v x) = O.view s (put w x)) ∧
  ∀ x y, 2 * O.tol < dist (O.point (put v x)) (O.point (put w y))

variable {O} {s : D} {n : ℕ} {E : Set (ℕ → ι)} {v w : List ι}

lemma Narrow.restrict (h : O.Narrow s (n+1) E) (hw : w.length = O.width) :
    O.Narrow (O.next s w) n (put w ⁻¹' E) := by
  obtain ⟨r,hr,b,d⟩ := O.ratio w hw
  intro x hx y hy eq
  have l := h (put w x) hx (put w y) hy (O.step s w hw x y eq)
  rw [d,b,b,← mul_add,mul_left_comm O.tol] at l
  exact le_of_mul_le_mul_left l hr

lemma Narrow.exclude (h : O.Narrow s (n+1) E) (b : O.Pair s v w)
    {x y : ℕ → ι} (hx : x ∈ put v ⁻¹' E) (hy : y ∈ put w ⁻¹' E) :
    O.view (O.next s v) x ≠ O.view (O.next s v) y := by
  intro eq
  have l := h (put v x) hx (put w y) hy
    ((O.step s v b.1 x y eq).trans (b.2.2.2.1 y))
  have up : O.scale (n+1) (put v x) + O.scale (n+1) (put w y) ≤ 2 := by
    linarith [O.bound (n+1) (put v x), O.bound (n+1) (put w y)]
  exact (b.2.2.2.2 x y).not_ge (l.trans
    ((mul_le_mul_of_nonneg_left up O.positive.le).trans_eq (mul_comm _ _)))

/-- The union after forgetting the branch is again narrow. Merely
bounding the two probabilities separately would lose the decay. -/
lemma Narrow.merge (h : O.Narrow s (n+1) E) (b : O.Pair s v w) :
    Disjoint (put v ⁻¹' E) (put w ⁻¹' E) ∧
      O.Narrow (O.next s v) n ((put v ⁻¹' E) ∪ (put w ⁻¹' E)) := by
  refine ⟨Set.disjoint_left.mpr fun _ hx hy ↦ h.exclude b hx hy rfl,?_⟩
  have r := h.restrict b.2.1
  rw [← b.2.2.1] at r
  intro x hx y hy eq
  rcases hx with xv|xw <;> rcases hy with yv|yw
  · exact h.restrict b.1 x xv y yv eq
  · exact (h.exclude b xv yw eq).elim
  · exact (h.exclude b yv xw eq.symm).elim
  · exact r x xw y yw eq

end Observation
end Branch

end RenewalWindow
end

/-! ### RenewalDecay -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Branch.Observation

variable {ι X D Z : Type*} [MetricSpace X] (O : Observation ι X D Z)
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (p : Measure ι) [IsProbabilityMeasure p] {δ : ℝ}
/-- Every state has a pair of alternatives, each of probability at
least δ. There is no periodicity condition on the state chain. -/
def Witnesses (O : Observation ι X D Z) (p : Measure ι) (δ : ℝ) : Prop :=
  ∀ s, ∃ v w, O.Pair s v w ∧ δ ≤ weight p v ∧ δ ≤ weight p w

theorem decay (hp : ∀ i, 0 < p.real {i}) (hd : δ ≤ 1) (h : O.Witnesses p δ)
    {E : Set (ℕ → ι)} (m : MeasurableSet E) {s : D} {n : ℕ} (e : O.Narrow s n E) :
    (iid p).real E ≤ (1 - δ/2)^n := by
  induction n generalizing E s with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    let c := (1-δ/2)^n
    have hc : 0 ≤ c := pow_nonneg (by linarith) n
    obtain ⟨v,w,b,hv,hw⟩ := h s
    have unit (a : List ι) (ha : a.length = O.width) :
        (iid p).real (put a ⁻¹' E) ≤ c :=
      ih (put_meas a m) (e.restrict ha)
    have md := e.merge b
    have l := ih ((put_meas v m).union (put_meas w m)) md.2
    rw [measureReal_union md.1 (put_meas w m)] at l
    rw [pow_succ']
    by_cases le : (iid p).real (put v ⁻¹' E) ≤ c/2
    · exact discount m hp v hv hc le fun a ha ↦ unit a (ha.trans b.1)
    · have lw : (iid p).real (put w ⁻¹' E) ≤ c/2 := by unfold c at *; linarith
      exact discount m hp w hw hc lw fun a ha ↦ unit a (ha.trans b.2.1)

/-- A decoder may change with n. The scale is the contraction of
the actual word, so the estimate also covers infinite loss moments. -/
theorem guess (hp : ∀ i, 0 < p.real {i}) (hd : δ ≤ 1) (h : O.Witnesses p δ)
    (s : D) (n : ℕ) (g : Z → X)
    (m : MeasurableSet {x | dist (O.point x) (g (O.view s x)) ≤ O.tol * O.scale n x}) :
    (iid p).real {x | dist (O.point x) (g (O.view s x)) ≤ O.tol * O.scale n x}
      ≤ (1 - δ/2)^n := by
  refine O.decay p hp hd h m (s := s) ?_
  intro x hx y hy eq
  change dist (O.point x) (g (O.view s x)) ≤ _ at hx
  change dist (O.point y) (g (O.view s y)) ≤ _ at hy
  rw [eq] at hx
  rw [mul_add]
  exact (dist_triangle_right _ _ _).trans (add_le_add hx hy)

end Branch.Observation

end RenewalWindow
end
