import SharpFresh

/-!
## A finite word forcing a return

A fixed finite itinerary visits the inverse of every reachable state.
The times of the visits can depend on the incoming state. The event of
realizing the itinerary has positive probability even for a non-atomic law.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G]

theorem read_split (u : ℕ → I) (n m : ℕ) :
    readWord u (n+m) = readWord u n ++ readWord (rest n u) m := by
  rw [← time_indices,← List.range'_append_1,List.map_append,time_indices,zero_add]
  congr 1
  apply List.ext_getElem
  · simp [read_length]
  · intro i hi hj
    simp [readWord,rest,Nat.add_comm]

theorem read_fixed {u v : ℕ → I} {n : ℕ} (eq : ∀ i < n, u i = v i) :
    readWord u n = readWord v n := by
  unfold readWord
  congr 1
  exact funext fun i => eq i i.isLt

def visits (q : I → G) (u : List I) (s : G) :=
  ∃ a b, u = a ++ b ∧ a ≠ [] ∧ state q a * s = 1

theorem visits.before {q : I → G} {u : List I} {s : G} (h : visits q u s)
    {x : ℕ → I} (hx : readWord x u.length = u) :
    ∃ k : ℕ, 0 < k ∧ k ≤ u.length ∧ state q (readWord x k) * s = 1 := by
  obtain ⟨a,b,rfl,ne,eq⟩ := h
  rw [List.length_append,read_split] at hx
  have ha : readWord x a.length = a := by
    simpa [read_length] using congrArg (List.take a.length) hx
  exact ⟨a.length,List.length_pos_iff.mpr ne,by simp,by rwa [ha]⟩

variable [TopologicalSpace I] [MeasurableSpace I] {p : Measure I} {q : I → G}

def reachable (p : Measure I) (q : I → G) (s : G) :=
  ∃ a : List I, (∀ i ∈ a, i ∈ p.support) ∧ state q a = s

theorem tour [Finite G] (p : Measure I) (q : I → G) (ne : p.support.Nonempty)
    (t : Finset G) :
    ∃ u : List I, u ≠ [] ∧ (∀ i ∈ u, i ∈ p.support) ∧
      ∀ s ∈ t, reachable p q s → visits q u s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := ne
    exact ⟨[i],by simp,by simpa using hi,by simp⟩
  | @insert s t _ ih =>
    obtain ⟨u,hu,su,done⟩ := ih
    by_cases hs : reachable p q s
    · obtain ⟨a,sa,rfl⟩ := hs
      let v := a ++ u
      let k := orderOf (state q v)
      let n := k+k-1
      have pk : 0 < k := orderOf_pos _
      let b := (List.replicate n v).flatten
      have sb : ∀ i ∈ b, i ∈ p.support := by
        intro i hi
        obtain ⟨w,hw,hwi⟩ := List.mem_flatten.mp hi
        have mem : i ∈ v := (List.mem_replicate.mp hw).2 ▸ hwi
        exact (List.mem_append.mp mem).elim (sa _) (su _)
      refine ⟨u++b, by simp [hu],fun i hi => (List.mem_append.mp hi).elim (su _) (sb _),?_⟩
      intro y hy reach
      rcases mem_insert.mp hy with rfl | old
      · refine ⟨u++b,[],by simp,by simp [hu],?_⟩
        rw [state_append,mul_assoc,← state_append]
        change state q b * state q v = 1
        rw [state_copies,← pow_succ,show n+1 = k+k by unfold n;omega,
          pow_add,show state q v ^ k = 1 from pow_orderOf_eq_one _,one_mul]
      · obtain ⟨l,r,rfl,x,y⟩ := done _ old reach
        exact ⟨l,r++b,List.append_assoc _ _ _,x,y⟩
    · refine ⟨u,hu,su,?_⟩
      intro y hy reach
      rcases mem_insert.mp hy with rfl | old
      · exact (hs reach).elim
      · exact done _ old reach

def sweep (p : Measure I) (q : I → G) (n : ℕ) : Set (ℕ → I) :=
  {u | ∀ s, reachable p q s →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ state q (readWord u k) * s = 1}

variable [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

theorem open_sweep (hq : Continuous q) (p : Measure I) (n : ℕ) :
    IsOpen (sweep p q n) := by
  classical
  unfold sweep
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro s
  by_cases hs : reachable p q s
  · simp only [hs,true_implies,Set.setOf_exists]
    apply isOpen_iUnion
    intro k
    by_cases range : 0 < k ∧ k ≤ n
    · simp only [range.1,range.2,true_and]
      exact (isOpen_discrete ({1} : Set G)).preimage
        ((continuous_state hq k).mul continuous_const)
    · simp [← and_assoc,range]
  · simp [hs]

variable [SecondCountableTopology I] [BorelSpace I] [IsProbabilityMeasure p]

theorem sweep_pos (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∃ n > 0, 0 < iid p (sweep p q n) := by
  classical
  letI := Fintype.ofFinite G
  have hs : ∀ᵐ i ∂p, i ∈ p.support := Measure.support_mem_ae
  obtain ⟨u,hu,su,all⟩ := tour p q hs.exists univ
  obtain ⟨x,hx,eq⟩ := extend_word hu su
  have mem : x ∈ sweep p q u.length := fun s hs => (all s (mem_univ _) hs).before eq
  exact ⟨u.length,List.length_pos_iff.mpr hu,
    (Measure.mem_support_iff_forall _).mp hx _ ((open_sweep hq _ _).mem_nhds mem)⟩

end FlagRecovery.Barrier.Passage.Sharp
end
