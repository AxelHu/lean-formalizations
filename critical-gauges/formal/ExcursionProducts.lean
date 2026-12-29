import ReductiveLaw

/-! Block identities hold also for empty prefixes. They do not require
an exceptional-set convention for paths that never return. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}

def factor (u v : Torus d) : Torus d := (u.1*v.1,u.2+v.2)

structure Joins (q : I → G) (r : List I → Torus d) : Prop where
  empty : r [] = (1,0)
  join : ∀ a b, state q a = 1 → state q b = 1 → r (a++b) = factor (r a) (r b)

theorem step_one (q : I → G) (x : ℕ → I) :
    state q (readWord x (firstReturn q x)) = 1 := by
  by_cases h : firstReturn q x = 0
  · simp [h,state,readWord]
  exact (first_hit (Nat.pos_of_ne_zero h)).2

theorem return_one (q : I → G) (x : ℕ → I) (n : ℕ) :
    state q (readWord x (times q x n)) = 1 := by
  induction n generalizing x with
  | zero => simp [times_zero,state,readWord]
  | succ n ih =>
    rw [times_start,read_split,state_append,step_one,mul_one]
    exact ih (advance q x)

def collect (y : ℕ → Torus d) (n : ℕ) : Torus d :=
  (((readWord y n).map Prod.fst).prod,((readWord y n).map Prod.snd).sum)

theorem assembled (j : Joins q r) (x : ℕ → I) (n : ℕ) :
    collect (stream (advance q) (emit q r) x) n = r (readWord x (times q x n)) := by
  induction n generalizing x with
  | zero => simp [collect,readWord,times_zero,j.empty]
  | succ n ih =>
    rw [times_start,read_split]
    erw [j.join _ _ (step_one q x) (return_one q (advance q x) n)]
    change _ = factor (emit q r x) (r (readWord (advance q x) (times q (advance q x) n)))
    rw [← ih]
    simp only [collect,read_more,List.map_cons,List.prod_cons,List.sum_cons]
    rfl

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {p : Measure I} [IsProbabilityMeasure p]

theorem derived (ct : ∀ n, Continuous fun x => r (readWord x n))
    (hq : Continuous q) (j : Joins q r)
    (dense : DenseIn entries (Set.range (fun w : Loop p q => (r w.val).1))) :
    Full ((iid p).map (emit q r)) := by
  intro H has
  apply H.derived dense
  have inc : ∀ w : Loop p q, H.has (r w.val).1 (r w.val).2 := by
    apply primitive_induction
    · exact fun w hw => has _ (visible ct hq w hw)
    · intro u v w eq hu hv
      rw [eq,j.join _ _ u.property.2.2 v.property.2.2]
      exact H.mul hu hv
  rintro _ ⟨w,rfl⟩
  exact ⟨_,inc w⟩

end Critical.Returns
