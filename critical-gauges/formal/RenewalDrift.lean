import RenewalProducts
import RenewalConditioning

/-! For injective actions the information still needed for the first
letter, once the current product is known, is nondecreasing with time.
We prove this directly on independent finite words. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*} [Countable A]

def initial (A : Type*) [Countable A] : Report (List A) (Option A) :=
  Report.point (measurable_of_countable List.head?)

/-- Product and first letter jointly. -/
def markedProduct (f : A → X → X) := (readProduct f).pair (initial A)

theorem marked_eq (f : A → X → X) (v w : List A) :
    markedProduct f v = markedProduct f w ↔
      branch f v = branch f w ∧ v.head? = w.head? := by
  change (readProduct f v, v.head?) = (readProduct f w, w.head?) ↔ _
  rw [Prod.mk.injEq,read_eq]

def joinPositions (f : A → X → X) (z : Positions f × Positions f) : Positions f :=
  ⟨z.1.val ∘ z.2.val,by
    obtain ⟨v,hv⟩ := z.1.property
    obtain ⟨w,hw⟩ := z.2.property
    refine ⟨v ++ w, ?_⟩
    rw [←hv,←hw]
    exact funext (branch_append f v w)⟩

theorem join_eq (f : A → X → X) (u v : List A) :
    joinPositions f (readProduct f u,readProduct f v) = readProduct f (u ++ v) :=
  Subtype.ext (funext (branch_append f u v)).symm

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p : Measure A}
    [IsProbabilityMeasure p] {f : A → X → X}

theorem marked_cost (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    (n : ℕ) :
    FiniteCost (draw p (n+1)) (markedProduct f) ∧
    H (draw p (n+1)) (markedProduct f) = letterH p + positionBits p f n := by
  let e := cons_map p n
  have a := both_cost cost (position_cost cost f n).1
  have step := equivalent_cost (Y := (markedProduct f).pull e.measurable) a.1
    (ae_of_all _ fun x => ae_of_all _ fun y => by
      change (y.1,readProduct f y.2) = (x.1,readProduct f x.2) ↔
        markedProduct f (y.1 :: y.2) = markedProduct f (x.1 :: x.2)
      rw [Prod.mk.injEq,read_eq,marked_eq,List.head?_cons,List.head?_cons,Option.some.injEq]
      constructor
      · rintro ⟨a,b⟩
        exact ⟨by rw [branch,branch,a,b],a⟩
      · rintro ⟨b,a⟩
        refine ⟨a,?_⟩
        rw [branch,branch,a] at b
        exact funext fun z => inj x.1 (congrFun b z))
  have c := (transfer e _).mp step.1
  refine ⟨c,?_⟩
  rw [← (pull_cost e c).2,step.2,a.2,H_product]
  rfl

theorem slope_decreases (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    (n k : ℕ) :
    positionBits p f (n+k+1) - positionBits p f (n+k) ≤
      positionBits p f (n+1) - positionBits p f n := by
  let m := n+1
  let R := readProduct f
  let P := R.both R
  let U := (initial A).pull
    (measurable_fst : Measurable (Prod.fst : List A × List A → List A))
  let Q := P.post (joinPositions f)
  let L := (draw p m).prod (draw p k)
  let e := draw_append p m k
  have a := both_cost (position_cost cost f m).1 (position_cost cost f k).1
  have b := both_cost (marked_cost cost inj n).1 (position_cost cost f k).1
  have c := equivalent_cost (Y := P.pair U) b.1
    (ae_of_all _ fun x => ae_of_all _ fun y => by
      change ((R y.1,y.1.head?),R y.2) = ((R x.1,x.1.head?),R x.2) ↔
        ((R y.1,R y.2),y.1.head?) = ((R x.1,R x.2),x.1.head?)
      simp only [Prod.mk.injEq]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩)
  have h : FiniteCost L Q ∧ H L Q = positionBits p f (m+k) := by
    have a' := pull_cost e (position_cost cost f (m+k)).1
    have b' := equivalent_cost (Y := Q) a'.1 (ae_of_all _ fun x => ae_of_all _ fun y => by
      change R (y.1 ++ y.2) = R (x.1 ++ x.2) ↔
        joinPositions f (R y.1,R y.2) = joinPositions f (R x.1,R x.2)
      rw [join_eq,join_eq])
    exact ⟨b'.1,b'.2.trans (a'.2.trans (H_product _ _ _))⟩
  have hm : m+k = n+k+1 := Nat.succ_add n k
  have v : FiniteCost (draw p (m+k)) (markedProduct f) ∧
      H (draw p (m+k)) (markedProduct f) = letterH p + positionBits p f (n+k) :=
    hm.symm ▸ marked_cost cost inj (n+k)
  have j := pull_cost e v.1
  have head : ∀ᵐ z ∂L, (z.1 ++ z.2).head? = z.1.head? := by
    have hx := (measurePreserving_fst (μ := draw p m) (ν := draw p k)).quasiMeasurePreserving.ae
      (size_draw p m)
    filter_upwards [hx] with z hz
    cases w : z.1 with
    | nil => change z.1.length = n+1 at hz; rw [w] at hz; simp at hz
    | cons i u => rfl
  have hv := equivalent_cost (Y := Q.pair U) j.1
    (head.mono fun x hx => head.mono fun y hy => by
      change (R (y.1 ++ y.2),(y.1 ++ y.2).head?) = (R (x.1 ++ x.2),(x.1 ++ x.2).head?) ↔
        (joinPositions f (R y.1,R y.2),y.1.head?) = (joinPositions f (R x.1,R x.2),x.1.head?)
      rw [hx,hy,join_eq,join_eq])
  have z : H L (P.pair U) - H L P ≤ H L (Q.pair U) - H L Q :=
    (predict_post (X := U) (Y := P) (joinPositions f) a.1 hv.1).2
  rw [c.2,hv.2,j.2,v.2,h.2,hm] at z
  change H _ ((markedProduct f).both (readProduct f)) - H _ (R.both R) ≤ _ at z
  dsimp only [R] at z
  rw [a.2,b.2,(marked_cost cost inj n).2,H_product,H_product] at z
  dsimp only [m] at z
  linarith only [z]

end Renewal
end
