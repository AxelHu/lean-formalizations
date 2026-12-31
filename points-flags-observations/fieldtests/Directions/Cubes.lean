import Directions.Increments

/-! # The inverse-volume estimate on nested grids -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Mesh

open Module

variable {d : ℕ} {r : ℝ} {N : ℕ} {x : Block d} {i : Address d}

def middle (r : ℝ) (i : Address d) : Block d :=
  fun j ↦ ((i j : ℝ)+1/2) * r

theorem cube_near (hr : 0 < r) (x : Block d) :
    dist x (middle r (index r x)) ≤ r/2 := by
  rw [dist_pi_le_iff (half_pos hr).le]
  intro j
  rw [Real.dist_eq,abs_le]
  have ht := slack (x := x j) hr
  dsimp only [middle,FirstCut.index]
  constructor <;> linarith only [ht.1,ht.2]

theorem interior_index (hr : 0 < r) (h : x ∈ ball (middle r i) (r/2)) :
    index r x = i := by
  funext j
  have ht := (dist_pi_lt_iff (half_pos hr)).mp (mem_ball.mp h) j
  rw [Real.dist_eq,abs_lt] at ht
  dsimp only [middle] at ht
  unfold FirstCut.index
  rw [Int.floor_eq_iff,le_div_iff₀ hr,div_lt_iff₀ hr]
  constructor <;> linarith only [ht.1,ht.2]

def parent (N : ℕ) (i : Address d) : Address d := fun j ↦ i j / N

theorem nested (r : ℝ) (N : ℕ) (x : Block d) :
    index (r*N) x = parent N (index r x) := by
  funext j
  simp only [FirstCut.index,parent,← div_div,Int.floor_div_natCast]

end Mesh

section Packing

open Module

variable {d : ℕ} {r : ℝ} {N : ℕ} {x : Block d} {i : Address d}

variable {L : ℝ} {A : Block d →ₗ[ℝ] Block d} {z : Block d}

theorem packing (hr : 0 < r) (hL : 0 < L) (ha : LinearMap.det A ≠ 0)
    (I : Finset (Address d))
    (h : ∀ i ∈ I, ball (middle r i) (r/2) ⊆ A ⁻¹' ball z (L * (r/2))) :
    (I.card : ℝ) ≤ |(LinearMap.det A)⁻¹| * L^d := by
  let m : Measure (Block d) := Measure.addHaar
  let U (i : Address d) := ball (middle r i) (r/2)
  have hd : (I : Set (Address d)).PairwiseDisjoint U := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ hx hy ↦
      hab ((interior_index hr hx).symm.trans (interior_index hr hy))
  have hu : m (⋃ i ∈ I, U i) = I.card * m (ball 0 (r/2)) := by
    rw [measure_biUnion_finset hd (fun _ _ ↦ measurableSet_ball)]
    calc
      _ = ∑ _i ∈ I, m (ball 0 (r/2)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold U
        rw [m.addHaar_ball_of_pos _ (half_pos hr),m.addHaar_ball_of_pos 0 (half_pos hr)]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have he : m (A ⁻¹' ball z (L * (r/2))) =
      ENNReal.ofReal (|(LinearMap.det A)⁻¹| * L^d) * m (ball 0 (r/2)) := by
    rw [m.addHaar_preimage_linearMap ha,m.addHaar_ball_of_pos _ (mul_pos hL (half_pos hr)),
      m.addHaar_ball_of_pos 0 (half_pos hr),finrank_pi,Fintype.card_fin,mul_pow,
      ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_mul (pow_nonneg hL.le _)]
    simp only [mul_assoc]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) (pow_nonneg hL.le _))).mp
  rw [ENNReal.ofReal_natCast]
  apply (ENNReal.mul_le_mul_iff_left (measure_ball_pos m (0:Block d) (half_pos hr)).ne'
    measure_ball_lt_top.ne).mp
  rw [← hu,← he]
  exact measure_mono (iUnion₂_subset h)

end Packing

section Enlarge

open Module

variable {d : ℕ} {r : ℝ} {N : ℕ} {x : Block d} {i : Address d}

variable {K : ℝ} {A : Block d →ₗ[ℝ] Block d} {z : Address d} {a : Block d}

/-- Backward image of a point under a word. -/
def pull (A : Block d →ₗ[ℝ] Block d) (a y : Block d) := A y + a

def visitors (r : ℝ) (N : ℕ) (A : Block d →ₗ[ℝ] Block d) (a : Block d)
    (z : Address d) : Set (Address d) :=
  {i | ∃ y, index (r*N) (pull A a y) = z ∧ index r y = i}

theorem enlarged (hr : 0 < r) (hn : 0 < N) (hk : 0 < K)
    (hA : ∀ x, ‖A x‖ ≤ K * ‖x‖)
    (hi : i ∈ visitors r N A a z) :
    ball (middle r i) (r/2) ⊆ A ⁻¹' ball (middle (r*N) z - a) ((N+2*K) * (r/2)) := by
  obtain ⟨y,hy,rfl⟩ := hi
  intro x hx
  have hp := cube_near (mul_pos hr (Nat.cast_pos.mpr hn)) (pull A a y)
  rw [hy] at hp
  rw [mem_preimage,mem_ball,← dist_add_right _ _ a,sub_add_cancel]
  apply lt_of_le_of_lt (dist_triangle _ (pull A a y) _)
  have ht := mem_ball.mp hx
  have hd' : dist x y < r := by
    refine (dist_triangle x (middle r (index r y)) y).trans_lt ?_
    rw [dist_comm _ y]
    exact (add_lt_add_of_lt_of_le ht (cube_near hr y)).trans_eq (add_halves _)
  have hh : dist (pull A a x) (pull A a y) < K*r := by
    rw [pull,pull,dist_add_right,dist_eq_norm,← map_sub]
    exact (hA _).trans_lt (mul_lt_mul_of_pos_left (show ‖x - y‖ < r by rwa [← dist_eq_norm]) hk)
  unfold pull at hh hp ⊢
  linarith only [hh,hp]

end Enlarge

section AffineCost

open Module

variable {d : ℕ} {r : ℝ} {N : ℕ} {x : Block d} {i : Address d}

variable {K : ℝ} {A : Block d →ₗ[ℝ] Block d} {z : Address d} {a : Block d}

def price (A : Block d →ₗ[ℝ] Block d) (N : ℕ) (K : ℝ) : ℝ :=
  d * log ((N:ℝ)+2*K) - log |LinearMap.det A|

theorem price_value (ha : LinearMap.det A ≠ 0) (hk : 0 < K) (N : ℕ) :
    exp (price A N K) = |(LinearMap.det A)⁻¹| * ((N:ℝ)+2*K)^d := by
  rw [price,exp_sub,exp_nat_mul,exp_log (by positivity : 0 < (N:ℝ)+2*K),
    exp_log (abs_pos.mpr ha),abs_inv,div_eq_inv_mul]

/-- Core affine covering bound. No singular vectors are used. The
same constant is valid at every coarse mesh r*N. -/
theorem cover_affine (hr : 0 < r) (hn : 0 < N) (hk : 0 < K)
    (ha : LinearMap.det A ≠ 0) (hA : ∀ x, ‖A x‖ ≤ K * ‖x‖)
    (a : Block d) (z : Address d) :
    ∃ L : Finset (Address d × Address d), (L.card : ℝ) ≤ exp (price A N K) ∧
      ∀ y : Block d, index (r*N) (pull A a y) = z →
        pair (index (r*N)) (index r) y ∈ L := by
  let S := visitors r N A a z
  have hb (I : Finset (Address d)) (h : (I : Set (Address d)) ⊆ S) :
      (I.card : ℝ) ≤ exp (price A N K) := by
    rw [price_value ha hk]
    exact packing hr (by positivity : 0 < (N:ℝ)+2*K) ha I
      (fun _ hi ↦ enlarged hr hn hk hA (h hi))
  have hs : S.Finite := by
    by_contra hi
    obtain ⟨n,hn'⟩ := exists_nat_gt (exp (price A N K))
    obtain ⟨I,hI,he⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn'.not_ge (he ▸ hb I hI)
  refine ⟨hs.toFinset.image (fun z ↦ (parent N z,z)),
    (Nat.cast_le.mpr Finset.card_image_le).trans (hb _ hs.coe_toFinset.subset),?_⟩
  intro y hy
  refine Finset.mem_image.mpr ⟨index r y,hs.mem_toFinset.mpr ⟨y,hy,rfl⟩,?_⟩
  rw [pair,nested]

theorem affine_code (μ : Measure (Block d)) [IsProbabilityMeasure μ]
    (hr : 0 < r) (hn : 0 < N) (hk : 0 < K) (ha : LinearMap.det A ≠ 0)
    (hA : ∀ x, ‖A x‖ ≤ K * ‖x‖) (a : Block d) (z : Address d)
    {b : ℝ} (hb : price A N K ≤ b) :
    codeSum μ (pair (index (r*N)) (index r)) (fun _ ↦ b)
      {y | index (r*N) (pull A a y) = z} ≤ 1 := by
  have hm : Measurable (pull A a) :=
    A.continuous_of_finiteDimensional.measurable.add_const a
  exact affordable (show Measurable (pair (index (r*N)) (index r)) from
      (index_m _).prodMk (index_m _))
    (fibres_m ((index_m _).comp hm) z) (cover_affine hr hn hk ha hA a z) (fun _ _ ↦ hb)

end AffineCost

end LocalTest.Masked.Directions
end
