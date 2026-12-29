import BranchMass

/-! A continuous coding map and exact preimages of all cylinders. -/
noncomputable section
namespace Critical.Cantor.Tree
open Filter Topology

abbrev Stream := ℕ → Bool

def part (x : Stream) (n : ℕ) := List.ofFn (fun i : Fin n => x i)

@[simp] theorem part_length (x : Stream) (n : ℕ) : (part x n).length = n := by
  simp [part]

theorem part_succ (x : Stream) (n : ℕ) : part x (n+1) = part x n ++ [x n] := by
  unfold part
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

variable {K : Set Point}

theorem agree_head (k : Attractor K) {i j : Bool} {x y : Point} (hx : x ∈ K)
    (hy : y ∈ K) (eq : branch i x = branch j y) : i = j := by
  cases i <;> cases j
  · rfl
  · exact False.elim (Set.disjoint_left.mp k.separation ⟨x,hx,rfl⟩ ⟨y,hy,eq.symm⟩)
  · exact False.elim (Set.disjoint_left.mp k.separation ⟨y,hy,rfl⟩ ⟨x,hx,eq⟩)
  · rfl

theorem label_unique (k : Attractor K) {v w : List Bool} (len : v.length = w.length)
    {x : Point} (hv : x ∈ cyl K v) (hw : x ∈ cyl K w) : v = w := by
  induction v generalizing w x with
  | nil => cases w <;> simp_all
  | cons i v ih =>
    cases w with
    | nil => simp at len
    | cons j w =>
      obtain ⟨a,ha,rfl⟩ := hv
      obtain ⟨b,hb,e⟩ := hw
      change branch j (word w b) = branch i (word v a) at e
      have eq := agree_head k (k.in_word w hb) (k.in_word v ha) e
      subst j
      have s := branch_inj i e
      have sub : v = w := ih (by simpa using len)
        (x := word v a) ⟨a,ha,rfl⟩ ⟨b,hb,s⟩
      rw [sub]

theorem limit_exists (k : Attractor K) (x : Stream) :
    (⋂ n, cyl K (part x n)).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_
    (k.compact.image (word_cont _)) (fun n => (k.compact.image (word_cont _)).isClosed)
  · intro n
    rw [part_succ]
    exact child_subset k _ _
  · exact fun _ => k.ne.image _

def code (k : Attractor K) (x : Stream) : Point := (limit_exists k x).choose

theorem code_mem (k : Attractor K) (x : Stream) (n : ℕ) :
    code k x ∈ cyl K (part x n) :=
  Set.mem_iInter.mp (limit_exists k x).choose_spec n

def box (w : List Bool) : Set Stream :=
  Set.pi (↑(Finset.range w.length)) (fun i => {w.getD i false})

theorem get_digit {w : List Bool} {i : ℕ} (h : i < w.length) :
    w.getD i false = w[i] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

theorem in_box (x : Stream) (w : List Bool) : x ∈ box w ↔ part x w.length = w := by
  rw [box,Set.mem_pi]
  constructor
  · intro h
    apply List.ext_getElem (part_length x w.length)
    intro i _ hi
    have q := h i (Finset.mem_range.mpr hi)
    rw [Set.mem_singleton_iff,get_digit hi] at q
    simpa only [part,List.getElem_ofFn] using q
  · intro h i hi
    have b := Finset.mem_range.mp hi
    have le : i < (part x w.length).length := by simpa
    have q : (part x w.length)[i] = w[i] := by simp only [h]
    rw [Set.mem_singleton_iff,get_digit b]
    simpa only [part,List.getElem_ofFn] using q

theorem code_preimage (k : Attractor K) (w : List Bool) :
    code k ⁻¹' cyl K w = box w := by
  ext x
  rw [Set.mem_preimage,in_box]
  constructor
  · exact fun h => label_unique k (part_length x _) (code_mem k x _) h
  · intro eq
    exact eq ▸ code_mem k x w.length

theorem code_cont (k : Attractor K) : Continuous (code k) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε he
  obtain ⟨n,sz⟩ := exists_pow_lt_of_lt_one (show 0 < ε/6 by positivity)
    (show (61:ℝ)/100 < 1 by norm_num)
  let w := part x n
  have open_box : IsOpen (box w) :=
    isOpen_set_pi (Finset.finite_toSet _) (fun _ _ => isOpen_discrete _)
  have at_x : x ∈ box w := by rw [in_box]; simp [w]
  filter_upwards [open_box.mem_nhds at_x] with y hy
  rw [← code_preimage k,Set.mem_preimage] at hy
  obtain ⟨a,ha,ea⟩ := hy
  obtain ⟨b,hb,eb⟩ := code_mem k x n
  have d : dist a b ≤ 6 := by
    linarith [k.bounded a ha,k.bounded b hb,dist_triangle a 0 b,dist_comm (0:Point) b]
  rw [← ea,← eb]
  refine (word_dist w a b).trans_lt ?_
  rw [show w.length=n from part_length x n]
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((61:ℝ)/100)^n)).trans_lt
    (by linarith)

end Critical.Cantor.Tree
