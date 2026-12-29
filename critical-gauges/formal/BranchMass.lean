import QuadFamily
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An arbitrary probability on the compactum with uniformly positive
conditional masses on both children. No independence is needed. -/

noncomputable section
namespace Critical.Cantor.Tree
open MeasureTheory Quad

variable {K : Set Point} {μ : Measure Point} {a : ℝ}

def cyl (K : Set Point) (w : List Bool) := word w '' K

@[simp] theorem root : cyl K [] = K := by simp [cyl,word]

theorem append_cyl (w v : List Bool) : cyl K (w ++ v) = word w '' cyl K v := by
  rw [cyl,append,Set.image_comp]
  rfl

theorem branch_inj (i : Bool) : Function.Injective (branch i) := by
  intro x y eq
  have h := congrFun eq 0
  have j := congrFun eq 1
  have l := congrFun eq 2
  cases i
  · norm_num [branch,left] at h j l
    ext a
    fin_cases a <;> linarith!
  · norm_num [branch,right,drift] at h j l
    ext a
    fin_cases a <;> linarith!

theorem word_inj (w : List Bool) : Function.Injective (word w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons i w ih => exact (branch_inj i).comp ih

theorem word_cont (w : List Bool) : Continuous (word w) := by
  let c : NNReal := ⟨(61/100 : ℝ)^w.length,by positivity⟩
  exact (LipschitzWith.of_dist_le' (K := c) (word_dist w)).continuous

theorem measurable_cyl (k : Attractor K) (w : List Bool) :
    MeasurableSet (cyl K w) :=
  (k.compact.image (word_cont w)).isClosed.measurableSet

theorem disjoint (k : Attractor K) (w : List Bool) :
    Disjoint (cyl K (w ++ [false])) (cyl K (w ++ [true])) := by
  rw [append_cyl,append_cyl,Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have eq := word_inj w e
  subst y
  exact Set.disjoint_left.mp k.separation hx hy

theorem split (k : Attractor K) (w : List Bool) :
    cyl K w = cyl K (w ++ [false]) ∪ cyl K (w ++ [true]) := by
  rw [append_cyl,append_cyl,← Set.image_union]
  exact congrArg (Set.image (word w)) k.split

theorem child_subset (k : Attractor K) (w : List Bool) (i : Bool) :
    cyl K (w++[i]) ⊆ cyl K w := by
  rw [append_cyl]
  apply Set.image_mono
  rintro _ ⟨x,hx,rfl⟩
  exact k.in_word _ hx

structure Balanced (K : Set Point) (μ : Measure Point) (a : ℝ) : Prop where
  total : μ.real K = 1
  lower : ∀ w : List Bool, ∀ i : Bool, a * μ.real (cyl K w) ≤ μ.real (cyl K (w++[i]))

theorem Balanced.path (b : Balanced K μ a) (p : 0 ≤ a) (w v : List Bool) :
    a^v.length * μ.real (cyl K w) ≤ μ.real (cyl K (w ++ v)) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [← List.append_assoc,List.length_append,List.length_singleton,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih p).trans (b.lower (w++v) i)

variable [IsProbabilityMeasure μ]

theorem mass_split (k : Attractor K) (μ : Measure Point) [IsProbabilityMeasure μ]
    (w : List Bool) (i : Bool) :
    μ.real (cyl K w) =
      μ.real (cyl K (w++[i])) + μ.real (cyl K (w++[!i])) := by
  conv => lhs; rw [split k w,measureReal_union (disjoint k w) (measurable_cyl k _)]
  cases i
  · rfl
  · exact add_comm _ _

theorem event_split (k : Attractor K) (μ : Measure Point) (E : Set Point)
    (w : List Bool) (i : Bool) :
    μ.real (cyl K w ∩ E) ≤
      μ.real (cyl K (w++[i]) ∩ E) + μ.real (cyl K (w++[!i]) ∩ E) := by
  conv => lhs; rw [split k w,Set.union_inter_distrib_right]
  cases i
  · exact measureReal_union_le _ _
  · rw [add_comm]
    exact measureReal_union_le _ _

/-- A uniform relative bound on all descendants can be charged only to
the part outside one successful descendant. -/
theorem save (k : Attractor K) (E : Set Point) {C : ℝ} (w v : List Bool)
    (skip : cyl K (w++v) ∩ E = ∅)
    (limit : ∀ l : List Bool, l.length ≤ v.length →
       μ.real (cyl K (w++l) ∩ E) ≤ C*μ.real (cyl K (w++l))) :
    μ.real (cyl K w ∩ E) ≤ C * (μ.real (cyl K w) - μ.real (cyl K (w++v))) := by
  induction v generalizing w with
  | nil => simp only [List.append_nil] at skip ⊢; simp [skip]
  | cons i v ih =>
    have eq : w ++ (i::v) = (w++[i]) ++ v := by simp
    rw [eq] at skip ⊢
    have sub (l : List Bool) (le : l.length ≤ v.length) :
        μ.real (cyl K (w++[i]++l) ∩ E) ≤ C * μ.real (cyl K (w++[i]++l)) := by
      simpa using limit (i::l) (by simpa using le)
    have main := ih (w++[i]) skip sub
    have side := limit [!i] (by simp)
    apply (event_split k μ E w i).trans
    rw [mass_split k μ w i]
    linarith only [main,side]

end Critical.Cantor.Tree
