import PositiveSupport

/-! The matrix marginal and the extra real coordinate can have arbitrary
dependence. Lift an arbitrary additive bill, then split off the determinant. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}


def boost (C : List I → SLg (Fin d)) (w : List (I × ℝ)) : Torus d :=
  (C (w.map Prod.fst),(w.map Prod.snd).sum)

def budget (m : I → ℝ) (i : I × ℝ) := m i.1 + |i.2|

theorem boost_bound {m : I → ℝ} (pos : ∀ i, 0 ≤ m i)
    (w : List (I × ℝ)) :
    |(w.map Prod.snd).sum| ≤ toll (budget m) w ∧
    toll m (w.map Prod.fst) ≤ toll (budget m) w := by
  induction w with
  | nil => simp [toll]
  | cons a w ih =>
    simp only [toll,List.map_cons,List.sum_cons,budget] at *
    constructor
    · exact (abs_add_le _ _).trans (add_le_add (le_add_of_nonneg_left (pos _)) ih.1)
    · exact add_le_add (le_add_of_nonneg_right (abs_nonneg _)) ih.2

theorem boost_join (C : List I → SLg (Fin d))
    (zero : C [] = 1)
    (app : ∀ a b, state q a = 1 → state q b = 1 → C (a++b) = C a*C b) :
    Joins (fun i : I × ℝ => q i.1) (boost C) where
  empty := by simp [boost,zero]
  join a b ha hb := by
    have x := app (a.map Prod.fst) (b.map Prod.fst)
      (by rw [state_map];exact ha) (by rw [state_map];exact hb)
    simp only [boost,List.map_append,List.sum_append,x,factor]

theorem boost_cont [TopologicalSpace I] (C : List I → SLg (Fin d))
    (ct : ∀ n, Continuous fun x => C (readWord x n)) (n : ℕ) :
    Continuous (fun x => boost C (readWord x n)) := by
  have f : Continuous (fun x : ℕ → I × ℝ => Prod.fst ∘ x) :=
    continuous_pi fun i => (continuous_apply i).fst
  have b : Continuous (fun x : ℕ → I × ℝ => (∑ i ∈ Finset.range n, (x i).2)) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).snd
  have a := (ct n).comp f
  convert a.prodMk b using 1
  funext x
  rw [boost,← read_map,← toll_prefix (m := (Prod.snd : I × ℝ → ℝ))]
  rfl

theorem boost_finite {X : Type} [MeasurableSpace X] {p : Measure X}
    [MeasurableSpace I] {g : X → I} (mg : Measurable g)
    {y : X → ℝ} (my : Measurable y) {m : I → ℝ} (mm : Measurable m)
    (sq : MemLp (m ∘ g) 2 p) (sy : MemLp y 2 p) :
    Integrable (fun v => budget m v ^ 2) (p.map (fun x => (g x,y x))) := by
  have meas : Measurable (budget m) := (mm.comp measurable_fst).add measurable_snd.abs
  rw [integrable_map_measure (meas.pow_const 2).aestronglyMeasurable
    (mg.prodMk my).aemeasurable]
  exact (sq.add sy.norm).integrable_sq

end Critical.Returns
