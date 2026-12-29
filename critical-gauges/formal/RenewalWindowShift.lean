import RenewalWindowData

/-! Translating an observation to a larger window can only increase
the conditional uncertainty. The letters outside the smaller window
are independent extra data. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Window

open Report
variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

abbrev Triple (A : Type*) := List A × List A × List A

def join (z : Triple A) := z.1 ++ (z.2.1 ++ z.2.2)

omit [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem join_take {t i : ℕ} {z : Triple A} (h : z.1.length = t)
    (hi : i ≤ z.2.1.length) : (join z).take (t+i) = z.1 ++ z.2.1.take i := by
  rw [join,List.take_add,← h,List.take_append_length,List.drop_left,
    List.take_append_of_le_length hi]

def frame (f : A → X → X) (i : ℕ) :=
  (identityReport (List A)).both ((view f i).both (identityReport (List A)))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem frame_eq (f : A → X → X) (i : ℕ) (x y : Triple A) :
    frame f i x = frame f i y ↔
      x.1 = y.1 ∧ view f i x.2.1 = view f i y.2.1 ∧ x.2.2 = y.2.2 := by
  change (x.1,(view f i x.2.1,x.2.2)) = (y.1,(view f i y.2.1,y.2.2)) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem frame_coarse {t i : ℕ} {x y : Triple A}
    (hx : x.1.length = t) (hy : y.1.length = t)
    (ix : i ≤ x.2.1.length) (iy : i ≤ y.2.1.length)
    (e : frame f i x = frame f i y) : view f (t+i) (join x) = view f (t+i) (join y) := by
  obtain ⟨a,b,c⟩ := (frame_eq _ _ _ _).mp e
  obtain ⟨q,r⟩ := (view_eq _ _ _ _).mp b
  rw [view_eq,join_take hx ix,join_take hy iy,a,r]
  refine ⟨?_,rfl⟩
  funext z
  simp only [join,branch_append,a,q,c]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem frame_step {t i : ℕ} {x y : Triple A}
    (hx : x.1.length = t) (hy : y.1.length = t)
    (ix : i < x.2.1.length) (iy : i < y.2.1.length) :
    frame f (i+1) x = frame f (i+1) y ↔ frame f i x = frame f i y ∧
      view f (t+(i+1)) (join x) = view f (t+(i+1)) (join y) := by
  constructor
  · intro e
    refine ⟨?_,frame_coarse hx hy ix iy e⟩
    obtain ⟨a,b,c⟩ := (frame_eq _ _ _ _).mp e
    exact (frame_eq _ _ _ _).mpr ⟨a,less (Nat.le_succ i) b,c⟩
  rintro ⟨e,h⟩
  obtain ⟨a,b,c⟩ := (frame_eq _ _ _ _).mp e
  refine (frame_eq _ _ _ _).mpr ⟨a,(view_eq _ _ _ _).mpr ⟨((view_eq _ _ _ _).mp b).1,?_⟩,c⟩
  have r := ((view_eq _ _ _ _).mp h).2
  rw [join_take hx ix,join_take hy iy,a] at r
  exact List.append_cancel_left r

/-- The two extra segments at the ends of the window are independent
of each other and of the inner segment. -/
theorem translate (cost : FiniteLetters p) (f : A → X → X)
    {n i : ℕ} (hi : i < n) (t s : ℕ) :
    d p f n i ≤ d p f (t+n+s) (t+i) := by
  let μ := (draw p t).prod ((draw p n).prod (draw p s))
  have concat : MeasurePreserving (join (A := A)) μ (draw p (t+(n+s))) :=
    (draw_append p t (n+s)).comp ((MeasurePreserving.id (draw p t)).prod (draw_append p n s))
  let S := {x : Triple A | x.1.length = t ∧ x.2.1.length = n}
  have full : ∀ᵐ x ∂μ, x ∈ S := by
    have a : MeasurePreserving Prod.fst μ (draw p t) := measurePreserving_fst
    have b : MeasurePreserving (fun x : Triple A => x.2.1) μ (draw p n) :=
      measurePreserving_fst.comp measurePreserving_snd
    exact (a.quasiMeasurePreserving.ae (size_draw p t)).and
      (b.quasiMeasurePreserving.ae (size_draw p n))
  have local_cost (k : ℕ) :
      FiniteCost μ (frame f k) ∧ H μ (frame f k) = t * letterH p +
        (H (draw p n) (view f k) + s * letterH p) := by
    have a := draw_cost cost t
    have b := draw_cost cost s
    have x := both_cost (view_finite cost f n k) b.1
    have y := both_cost a.1 x.1
    refine ⟨y.1,?_⟩
    exact y.2.trans (by rw [a.2,x.2,b.2])
  have one := local_cost i
  have two := local_cost (i+1)
  have three := pull_cost concat (view_finite cost f (t+(n+s)) (t+i))
  have four := pull_cost concat (view_finite cost f (t+(n+s)) (t+(i+1)))
  have h := compare_increments two.1 one.1 three.1 four.1 full
    (fun _ hx _ hy e => frame_coarse hx.1 hy.1 (hi.le.trans_eq hx.2.symm)
      (hi.le.trans_eq hy.2.symm) e)
    (fun _ _ _ _ e => less (Nat.le_succ (t+i)) e)
    (fun _ hx _ hy => frame_step hx.1 hy.1 (hi.trans_eq hx.2.symm) (hi.trans_eq hy.2.symm))
  rw [two.2,one.2,three.2,four.2] at h
  rw [d,d,Nat.add_assoc t n s, Nat.add_assoc t i 1]
  linarith only [h]

end Renewal.Window
end
