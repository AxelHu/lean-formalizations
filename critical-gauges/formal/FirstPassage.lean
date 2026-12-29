import HitProbability


/-! The canonical carrier consists of points with unbounded excess.
For each threshold the first passages are a countable disjoint family. -/

noncomputable section
namespace Critical.Cantor.Walk
open MeasureTheory Tree

variable {K : Set Point} {p H : ℝ} {x : Point} {u v : Path}

def Passage (p H : ℝ) :=
  {w : Path // H ≤ excess p w ∧ ∀ n : ℕ, n < w.length → excess p (w.take n) < H}

instance passage_count (p H : ℝ) : Countable (Passage p H) := by
  unfold Passage Path
  infer_instance

def ever (K : Set Point) (p H : ℝ) := ⋃ n : ℕ, reached K p H n

def carrier (K : Set Point) (p : ℝ) := ⋂ n : ℕ, ever K p n

theorem ever_iff : x ∈ ever K p H ↔ ∃ w : Path, H ≤ excess p w ∧ x ∈ cyl K w := by
  rw [ever,Set.mem_iUnion]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨w,_,e,hx⟩ := reached_iff.mp h
    exact ⟨w,e,hx⟩
  · rintro ⟨w,e,hx⟩
    exact ⟨w.length,reached_iff.mpr ⟨w,le_rfl,e,hx⟩⟩

theorem take_mem (k : Attractor K) (n : ℕ) (hx : x ∈ cyl K u) :
    x ∈ cyl K (u.take n) := by
  have eq : cyl K u = word (u.take n) '' cyl K (u.drop n) := by
    rw [← append_cyl,List.take_append_drop]
  rw [eq] at hx
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hx
  exact ⟨_,k.in_word (u.drop n) hz,rfl⟩

theorem short_equal (k : Attractor K) {a b : Passage p H}
    (ha : x ∈ cyl K a.val) (hb : x ∈ cyl K b.val)
    (le : a.val.length ≤ b.val.length) : a = b := by
  have e := label_unique k (List.length_take_of_le le).symm ha (take_mem k _ hb)
  rcases le.eq_or_lt with eq|lt
  · rw [eq,List.take_length] at e
    exact Subtype.ext e
  · have bad := b.property.2 _ lt
    rw [← e] at bad
    exact False.elim ((not_lt.mpr a.property.1) bad)

theorem apart (k : Attractor K) (p H : ℝ) :
    Pairwise (Function.onFun Disjoint (fun a : Passage p H => cyl K a.val)) := by
  intro a b ne
  rw [Function.onFun,Set.disjoint_left]
  intro x ha hb
  rcases le_total a.val.length b.val.length with le|le
  · exact ne (short_equal k ha hb le)
  · exact ne (short_equal k hb ha le).symm

theorem first_cover (k : Attractor K) (p H : ℝ) :
    ever K p H = ⋃ a : Passage p H, cyl K a.val := by
  classical
  ext x
  rw [ever_iff,Set.mem_iUnion]
  constructor
  · rintro ⟨w,e,hx⟩
    have t : ∃ n, H ≤ excess p (w.take n) := ⟨w.length,by rwa [List.take_length]⟩
    have b := Nat.find_spec t
    have u : ∀ n : ℕ, n < (w.take (Nat.find t)).length →
        excess p ((w.take (Nat.find t)).take n) < H := by
      intro n hn
      rw [List.length_take] at hn
      have le := (lt_min_iff.mp hn).1
      rw [List.take_take,min_eq_left le.le]
      exact lt_of_not_ge (Nat.find_min t le)
    exact ⟨⟨_,b,u⟩,take_mem k _ hx⟩
  · rintro ⟨a,hx⟩
    exact ⟨a.val,a.property.1,hx⟩

theorem carrier_measurable (k : Attractor K) (p : ℝ) : MeasurableSet (carrier K p) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => (hit_compact k _ _ _ _).measurableSet

theorem carrier_sub (k : Attractor K) (p : ℝ) : carrier K p ⊆ K := by
  intro x hx
  obtain ⟨w,_,a,ha,rfl⟩ := ever_iff.mp (Set.mem_iInter.mp hx 0)
  exact k.in_word w ha

theorem carrier_high (H : ℝ) : carrier K p ⊆ ever K p H := by
  obtain ⟨m,le⟩ := exists_nat_gt H
  intro x hx
  obtain ⟨w,h,hx⟩ := ever_iff.mp (Set.mem_iInter.mp hx m)
  exact ever_iff.mpr ⟨w,le.le.trans h,hx⟩

theorem ever_full (k : Attractor K) (c : Centered p) (h : 0 < H) :
    source k c.1 (ever K p H)ᶜ = 0 := by
  rw [← measureReal_eq_zero_iff]
  by_contra! bad
  have t := lt_of_le_of_ne measureReal_nonneg (Ne.symm bad)
  obtain ⟨n,r⟩ := c.hit h t
  rw [← unhit k c.1] at r
  exact (not_lt.mpr (measureReal_mono (Set.compl_subset_compl.mpr
    (Set.subset_iUnion (reached K p H) n)))) r

theorem carrier_full (k : Attractor K) (c : Centered p) :
    source k c.1 (carrier K p)ᶜ = 0 := by
  rw [carrier,Set.compl_iInter]
  apply measure_iUnion_null
  intro i
  refine measure_mono_null (Set.compl_subset_compl.mpr ?_) (ever_full k c
    (show 0 < (i:ℝ)+1 by positivity))
  intro x hx
  obtain ⟨w,e,hx⟩ := ever_iff.mp hx
  exact ever_iff.mpr ⟨w,by linarith,hx⟩

end Critical.Cantor.Walk
