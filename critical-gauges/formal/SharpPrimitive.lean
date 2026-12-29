import SharpKernelGroup

/-!
## The actual first-return alphabet

The group argument used arbitrary positive loops in the finite quotient.
Here they are split into primitive loops. The assertion survives every
restriction and quotient of a representation.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp
open Address Irreducible

variable {I G V : Type*} [Group G] [TopologicalSpace I] [MeasurableSpace I]
  {p : Measure I} {q : I → G}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def Primitive (u : Loop p q) :=
  ∀ a b : List I, u.val = a ++ b → a ≠ [] → state q a = 1 → b = []

theorem primitive_after {u : Loop p q} (h : Primitive u) {x : ℕ → I}
    (hx : readWord x u.val.length = u.val) :
    firstReturn q x = u.val.length := by
  have good : hit q x u.val.length :=
    ⟨List.length_pos_iff.mpr u.property.1,by rw [hx]; exact u.property.2.2⟩
  obtain ⟨pos,le⟩ := first_min good
  let k := firstReturn q x
  have eq : u.val = readWord x k ++ readWord (rest k x) (u.val.length-k) := by
    rw [← read_split,Nat.add_sub_of_le le,hx]
  have ne : readWord x k ≠ [] := List.length_pos_iff.mp (by rw [read_length]; exact pos)
  have emp := h _ _ eq ne (first_hit pos).2
  rw [emp,List.append_nil] at eq
  exact (read_length x k).symm.trans (congrArg List.length eq.symm)

theorem first_primitive {u : Loop p q} {x : ℕ → I}
    (hx : readWord x (firstReturn q x) = u.val) : Primitive u := by
  intro a b e ne eq
  have len := congrArg List.length (hx.trans e)
  rw [read_length,List.length_append] at len
  have h : readWord x (a.length+b.length) = a ++ b := by rw [← len,hx,e]
  rw [read_split] at h
  have ha : readWord x a.length = a := by
    simpa [read_length] using congrArg (List.take a.length) h
  have le := (first_min (q := q) (u := x) (k := a.length)
    ⟨List.length_pos_iff.mpr ne,by rwa [ha]⟩).2
  exact List.length_eq_zero_iff.mp (by omega)

/-- Positive products of loops are multiplicative in chronological order. -/
def Concatenates (T : Loop p q → V →L[ℝ] V) :=
  ∀ u v w : Loop p q, w.val = u.val ++ v.val → T w = T v * T u

theorem primitive_induction {P : Loop p q → Prop}
    (base : ∀ u, Primitive u → P u)
    (join : ∀ u v w : Loop p q, w.val = u.val ++ v.val → P u → P v → P w) :
    ∀ u, P u := by
  intro u
  suffices ∀ n : ℕ, ∀ u : Loop p q, u.val.length = n → P u from this _ u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w len
    by_cases simple : Primitive w
    · exact base _ simple
    unfold Primitive at simple
    push Not at simple
    obtain ⟨a,b,e,ne,eq,nb⟩ := simple
    have support : Supported p (a++b) := e ▸ (show Supported p w.val from w.property.2.1)
    have q1 := w.property.2.2
    rw [e,state_append,eq,mul_one] at q1
    let u : Loop p q := ⟨a,ne,fun i hi => support i (List.mem_append_left _ hi),eq⟩
    let v : Loop p q := ⟨b,nb,fun i hi => support i (List.mem_append_right _ hi),q1⟩
    rw [e,List.length_append] at len
    have ap := List.length_pos_iff.mpr ne
    have bp := List.length_pos_iff.mpr nb
    exact join u v w e (ih a.length (by omega) u rfl) (ih b.length (by omega) v rfl)

variable {T : Loop p q → V →L[ℝ] V}

theorem Concatenates.generated (h : Concatenates T) {S : Set (V →L[ℝ] V)}
    (sub : ∀ u, Primitive u → T u ∈ S) :
    ∀ u, T u ∈ Submonoid.closure S := by
  apply primitive_induction (P := fun u => T u ∈ Submonoid.closure S)
  · exact fun u hu => Submonoid.subset_closure (sub u hu)
  · intro u v w eq a b
    rw [h u v w eq]
    exact Submonoid.mul_mem _ b a

theorem Concatenates.strong (h : Concatenates T) (si : Strong T)
    {D : Type*} {P : D → V →L[ℝ] V}
    (sub : ∀ u, Primitive u → ∃ i, P i = T u) : Strong P := by
  intro F fin proper stable
  apply si F fin proper
  let valid := fun u => ∀ x ∈ covered F, T u x ∈ covered F
  apply primitive_induction (P := valid)
  · intro u hu
    obtain ⟨i,e⟩ := sub _ hu
    exact fun x hx => by rw [← e]; exact stable i x hx
  · intro u v w eq a b x hx
    rw [h u v w eq]
    exact b _ (a _ hx)

end FlagRecovery.Barrier.Passage.Sharp
end
