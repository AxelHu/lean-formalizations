import ExactThinning

/-! ### ObserverStart -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} {x y u : ℕ → A} {m n : ℕ} {s : List A}

def start (n : ℕ) (x : ℕ → A) : List A := List.ofFn (takeWord n x)

@[simp] lemma size (n : ℕ) (x : ℕ → A) : (start n x).length = n := by
  simp [start]

@[simp] lemma empty_word (x : ℕ → A) : start 0 x = [] := by simp [start]

lemma start_succ (n : ℕ) (x : ℕ → A) :
    start (n+1) x = x 0 :: start n (tailSeq 1 x) := by
  unfold start
  rw [List.ofFn_succ]
  rfl

lemma same_start : start n x = start n y ↔ x ∈ begins n y := by
  constructor
  · intro h i hi
    exact congrFun (List.ofFn_injective h) ⟨i,hi⟩
  exact fun h ↦ congrArg List.ofFn (funext fun i ↦ h _ i.isLt)

def cylinder (s : List A) := {x : ℕ → A | start s.length x = s}

@[simp] lemma cylinder_start (n : ℕ) (u : ℕ → A) : cylinder (start n u) = begins n u := by
  ext
  simp only [cylinder,mem_setOf_eq,size,same_start]

lemma contains (n : ℕ) (u : ℕ → A) : u ∈ cylinder (start n u) := by
  rw [cylinder_start]
  exact fun _ _ ↦ rfl

lemma cylinder_prefix (h : x ∈ cylinder s) : start s.length x = s := h

lemma cast_length (h : start n x = start m y) : n = m := by
  simpa using congrArg List.length h

lemma extend (s : List A) (x : ℕ → A) (n : ℕ) :
    (s ++ [x 0]) ++ start n (tailSeq 1 x) = s ++ start (n+1) x := by
  rw [List.append_assoc,start_succ]
  rfl

scoped instance listSpace : MeasurableSpace (List A) := ⊤

scoped instance listSingle : MeasurableSingletonClass (List A) where
  measurableSet_singleton _ := trivial

lemma cylinder_event [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (s : List A) : MeasurableSet (cylinder s) :=
  ((measurable_of_countable List.ofFn).comp
    (measurable_takeWord s.length)) (measurableSet_singleton s)

end FlagRecovery.Erasure
end

/-! ### ObserverModulus -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A Z : Type*} [MetricSpace Z]
    {g : (ℕ → A) → Z} {r : ℝ} {s : List A} {x y : ℕ → A}

/-- All finite words on which the prescribed resolution has not
yet been reached. A fibre of diameter exactly r no longer counts. -/
def wide (g : (ℕ → A) → Z) (r : ℝ) :=
  {s : List A | ∃ x ∈ cylinder s, ∃ y ∈ cylinder s, r < dist (g x) (g y)}

variable [TopologicalSpace A] [T2Space A]

lemma begins_closed (n : ℕ) (u : ℕ → A) : IsClosed (begins n u) := by
  simp only [begins,setOf_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_apply i) continuous_const

lemma cylinder_closed (s : List A) : IsClosed (cylinder s) := by
  by_cases h : (cylinder s).Nonempty
  · obtain ⟨w,hw⟩ := h
    have hh := cylinder_start s.length w
    rw [cylinder_prefix hw] at hh
    rw [hh]
    exact begins_closed _ _
  rw [not_nonempty_iff_eq_empty.mp h]
  exact isClosed_empty

variable [CompactSpace A]

lemma modulus (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    ∃ n, ∀ x y, x ∈ begins n y → dist (g x) (g y) < r := by
  by_contra! h
  let S := fun n : ℕ ↦ {q : (ℕ → A) × (ℕ → A) | q.1 ∈ begins n q.2 ∧
    r ≤ dist (g q.1) (g q.2)}
  have hc (n) : IsClosed (S n) := by
    have he : IsClosed {q : (ℕ → A) × (ℕ → A) | q.1 ∈ begins n q.2} := by
      change IsClosed {q : (ℕ → A) × (ℕ → A) | ∀ i < n, q.1 i = q.2 i}
      simp only [setOf_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i).comp continuous_snd)
    exact he.inter (isClosed_le continuous_const
      ((hg.comp continuous_fst).dist (hg.comp continuous_snd)))
  have hd (i : ℕ) : S (i+1) ⊆ S i :=
    fun _ hu ↦ ⟨fun j hj ↦ hu.1 j (by omega),hu.2⟩
  have hn (i) : (S i).Nonempty := by
    obtain ⟨u,v,hv,ht⟩ := h i
    exact ⟨(u,v),hv,ht⟩
  obtain ⟨⟨u,v⟩,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (hc _).isCompact hc
  have he : u = v := funext fun j ↦ (mem_iInter.mp hu (j+1)).1 j (by omega)
  have he' : r ≤ dist (g u) (g v) := (mem_iInter.mp hu 0).2
  rw [he,dist_self] at he'
  exact hr.not_ge he'

end FlagRecovery.Erasure
end

/-! ### ObserverCatalog -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A Z : Type*} [MetricSpace Z]
    {g : (ℕ → A) → Z} {r : ℝ} {s : List A} {x y : ℕ → A}


variable [TopologicalSpace A] [T2Space A] [CompactSpace A] [Finite A]

lemma wide_finite (hg : Continuous g) (hr : 0 < r) : (wide g r).Finite := by
  obtain ⟨N,hN⟩ := modulus hg hr
  let T := fun n : ℕ ↦ range (List.ofFn (n := n) (α := A))
  have hf : (⋃ n ∈ Finset.range N, T n).Finite :=
    (Finset.range N).finite_toSet.biUnion fun n _ ↦ finite_range _
  apply hf.subset
  rintro s ⟨x,hx,y,hy,h⟩
  have hs : x ∈ begins s.length y :=
    same_start.mp ((cylinder_prefix hx).trans (cylinder_prefix hy).symm)
  have ht : s.length < N :=
    lt_of_not_ge fun he ↦ h.not_ge (hN x y fun i hi ↦ hs i (hi.trans_le he)).le
  exact mem_biUnion (Finset.mem_range.mpr ht) ⟨takeWord s.length x,cylinder_prefix hx⟩

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Finite A] in
lemma choose_tapes (g : (ℕ → A) → Z) (r : ℝ) :
    ∃ u : wide g r → ℕ → A, ∀ i, start i.val.length (u i) = i.val := by
  have h (i : wide g r) : ∃ x : ℕ → A, start i.val.length x = i.val := by
    obtain ⟨x,hx,_⟩ := i.property
    exact ⟨x,cylinder_prefix hx⟩
  exact Classical.axiomOfChoice h

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Finite A] in
lemma distinct_tapes {u : wide g r → ℕ → A}
    (h : ∀ i, start i.val.length (u i) = i.val) (i j : wide g r) (hl : i.val.length = j.val.length)
    (he : ∀ k < i.val.length, u i k = u j k) : i = j := by
  apply Subtype.ext
  exact (h i).symm.trans <| (same_start.mpr he).trans
    ((congrArg (fun k ↦ start k (u j)) hl).trans (h j))

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Finite A] in
lemma listed_short [Fintype (wide g r)] :
    ∃ N, ∀ i : wide g r, i.val.length < N := by
  refine ⟨Finset.univ.sup (fun i : wide g r ↦ i.val.length) + 1,?_⟩
  exact fun i ↦ Nat.lt_succ_of_le (Finset.le_sup (f := fun i : wide g r ↦ i.val.length)
    (Finset.mem_univ i))

end FlagRecovery.Erasure
end
