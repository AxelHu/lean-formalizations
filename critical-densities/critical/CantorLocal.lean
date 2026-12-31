import CantorTarget
import CantorRows

/-! Distance intervals on every cylinder and every relatively open set. -/

noncomputable section
namespace Critical.Cantor

variable {K : Set Point}

theorem branch_dist (i : Bool) (x y : Point) :
    dist (branch i x) (branch i y) ≤ (61/100) * dist x y := by
  cases i
  · exact left_dist x y
  · exact right_dist x y

theorem word_dist (w : List Bool) (x y : Point) :
    dist (word w x) (word w y) ≤ (61/100)^w.length * dist x y := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    refine (branch_dist i (word w x) (word w y)).trans ?_
    rw [List.length_cons,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem Attractor.in_word (k : Attractor K) (w : List Bool) : Set.MapsTo (word w) K K := by
  induction w with
  | nil => exact fun _ h => h
  | cons i w ih =>
    cases i
    · exact k.in_left.comp ih
    · exact k.in_right.comp ih

theorem Attractor.coding (k : Attractor K) (n : ℕ) (x : Point) (hx : x ∈ K) :
    ∃ w : List Bool, w.length = n ∧ x ∈ word w '' K := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    rw [k.split] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · obtain ⟨w,len,z,hz,rfl⟩ := ih _ hy
      exact ⟨false :: w,by simp [len],z,hz,rfl⟩
    · obtain ⟨w,len,z,hz,rfl⟩ := ih _ hy
      exact ⟨true :: w,by simp [len],z,hz,rfl⟩

theorem Attractor.inside (k : Attractor K) {U : Set Point} (h : IsOpen U)
    (x : Point) (hx : x ∈ K ∩ U) : ∃ w : List Bool, word w '' K ⊆ K ∩ U := by
  obtain ⟨δ,p,sub⟩ := Metric.isOpen_iff.mp h x hx.2
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ/6 by positivity) (show (61:ℝ)/100 < 1 by norm_num)
  obtain ⟨w,len,z,hz,eq⟩ := k.coding n x hx.1
  refine ⟨w,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨k.in_word w hy,sub (Metric.mem_ball.mpr ?_)⟩
  rw [← eq]
  refine (word_dist w y z).trans_lt ?_
  rw [len]
  have b : dist y z ≤ 6 := by
    linarith [dist_triangle y 0 z,dist_comm (0 : Point) z,k.bounded y hy,k.bounded z hz]
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((61:ℝ)/100)^n)).trans_lt
    (by linarith)

theorem Tested.interval {f : Point → ℝ} (k : Attractor K) (t : Tested K f)
    {L : ℝ} (lp : 0 < L)
    (bnd : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y) :
    ∃ u v, u < v ∧ Set.Icc u v ⊆ f '' K := by
  rcases t.nonzero with ⟨_,_,h,p⟩ | ⟨n,_,_,_,h,p⟩
  · exact h.interval k p lp bnd
  · have m : Set.MapsTo (shrink n ∘ right) K K := (k.shrinks n).comp k.in_right
    have b : ∀ x ∈ K, ∀ y ∈ K,
        dist (f (shrink n (right x))) (f (shrink n (right y))) ≤ L * dist x y := by
      intro x hx y hy
      refine (bnd _ (m hx) _ (m hy)).trans ?_
      apply mul_le_mul_of_nonneg_left _ lp.le
      exact (shrink_dist n _ _).trans ((right_dist x y).trans
        (by linarith [dist_nonneg (x := x) (y := y)]))
    obtain ⟨c,d,lt,sub⟩ := h.interval k p lp b
    refine ⟨c,d,lt,sub.trans ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,m hx,rfl⟩

theorem word_square (k : Attractor K) (z : Point) (w : List Bool) :
    ∃ u v, u < v ∧ Set.Icc u v ⊆ square z '' (word w '' K) := by
  rw [← Set.image_comp]
  have p : 0 < bound z := by unfold bound; positivity
  apply (tested_word k w z).interval k p
  intro x hx y hy
  refine (square_lipschitz k z _ _ (k.in_word w hx) (k.in_word w hy)).trans ?_
  apply mul_le_mul_of_nonneg_left _ p.le
  apply (word_dist w x y).trans
  exact mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num))

theorem cylinder_interval (k : Attractor K) (z : Point) (w : List Bool) :
    ∃ u v, 0 ≤ u ∧ u < v ∧ Set.Icc u v ⊆ distance z '' (word w '' K) := by
  obtain ⟨a,b,ab,sub⟩ := word_square k z w
  have ha : 0 ≤ a := by
    obtain ⟨x,_,eq⟩ := sub (show a ∈ Set.Icc a b from ⟨le_rfl,ab.le⟩)
    rw [← eq]
    unfold square
    positivity
  refine ⟨_,_,Real.sqrt_nonneg a,Real.sqrt_lt_sqrt ha ab,?_⟩
  rintro t ⟨lo,hi⟩
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans lo
  have u : t^2 ∈ Set.Icc a b := by
    constructor
    · exact (Real.sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) lo 2)
    · exact (pow_le_pow_left₀ ht hi 2).trans_eq (Real.sq_sqrt (ha.trans ab.le))
  obtain ⟨x,hx,e⟩ := sub u
  exact ⟨x,hx,by rw [distance,e,Real.sqrt_sq ht]⟩

theorem distance_continuous (z : Point) : Continuous (distance z) := by
  have h (i : Fin 3) : Continuous (fun x : Point => (x i - z i)^2) :=
    ((continuous_apply i).sub continuous_const).pow 2
  exact Real.continuous_sqrt.comp (((h 0).add (h 1)).add (h 2))

theorem local_intervals (k : Attractor K) (z : Point) {U : Set Point} (h : IsOpen U)
    (ne : (K ∩ U).Nonempty) :
    ∃ u v, 0 ≤ u ∧ u < v ∧ Set.Icc u v ⊆ distance z '' (K ∩ U) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨w,sub⟩ := k.inside h x hx
  obtain ⟨u,v,lo,lt,b⟩ := cylinder_interval k z w
  exact ⟨u,v,lo,lt,b.trans (Set.image_mono sub)⟩

theorem dense_interior (k : Attractor K) (z : Point) :
    closure (interior (distance z '' K)) = distance z '' K := by
  refine Set.Subset.antisymm (closure_minimal interior_subset
    (k.compact.image (distance_continuous z)).isClosed) ?_
  rintro _ ⟨x,hx,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  have h := (distance_continuous z).isOpen_preimage _ (Metric.isOpen_ball
    (x := distance z x) (ε := ε))
  obtain ⟨a,b,_,ab,sub⟩ := local_intervals k z h ⟨x,hx,Metric.mem_ball_self ep⟩
  obtain ⟨c,lo,hi⟩ := exists_between ab
  have all : Set.Ioo a b ⊆ distance z '' K :=
    Set.Ioo_subset_Icc_self.trans (sub.trans (Set.image_mono Set.inter_subset_left))
  obtain ⟨y,hy,e⟩ := sub (show c ∈ Set.Icc a b from ⟨lo.le,hi.le⟩)
  refine ⟨c,interior_maximal all isOpen_Ioo ⟨lo,hi⟩,?_⟩
  rw [dist_comm,← e]
  exact Metric.mem_ball.mp hy.2

theorem example_local :
    ∃ K : Set Point, Attractor K ∧ (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      ∀ z : Point, closure (interior (distance z '' K)) = distance z '' K ∧
        ∀ U : Set Point, IsOpen U → (K ∩ U).Nonempty →
          ∃ u v, 0 ≤ u ∧ u < v ∧ Set.Icc u v ⊆ distance z '' (K ∩ U) :=
  ⟨dust,attractor,unique,attractor.separation,fun z =>
    ⟨dense_interior attractor z,fun _ h ne => local_intervals attractor z h ne⟩⟩

end Critical.Cantor
