import SharpFlags
import SharpFloor

/-!
## Active branches and the sharp lower limit on the return clock

Maximizing separately in each coordinate is essential. The Hilbert vectors
are not made independent and the same path drives the entire tuple.
-/

noncomputable section
open Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {J K : Type*} [Fintype J]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ℕ → E} {P : J → Set (ℝ × E)} {a : K → J → ℝ} {L : J → ℝ}

/-- A branch is active at zero if its total deterministic drift is zero. -/
def weight (a : K → J → ℝ) (L : J → ℝ) (k : K) := ∑ j, a k j * L j

structure Critical (a : K → J → ℝ) (P : J → Set (ℝ × E)) (L : J → ℝ) : Prop where
  positive : ∀ k j, 0 ≤ a k j
  top : ∀ j, ∃ z, (L j, z) ∈ P j
  maximal : ∀ j, ∀ p ∈ P j, p.1 ≤ L j
  active : ∃ k, weight a L k = 0
  critical : ∀ k, weight a L k ≤ 0

/-- One active diagonal factor per coordinate and one active branch. -/
def vectors (a : K → J → ℝ) (P : J → Set (ℝ × E)) (L : J → ℝ) : Set E :=
  {y | ∃ k, weight a L k = 0 ∧ ∃ z : J → E, (∀ j, (L j, z j) ∈ P j) ∧
    y = ∑ j, a k j • z j}

theorem Critical.nonempty (h : Critical a P L) : (vectors a P L).Nonempty := by
  obtain ⟨k,hk⟩ := h.active
  choose z hz using h.top
  exact ⟨_,k,hk,z,hz,rfl⟩

variable [Fintype K] [Nonempty K]

omit [Nonempty K] in
theorem finite_vectors (f : ∀ j, (P j).Finite) : (vectors a P L).Finite := by
  classical
  letI : ∀ j, Fintype (P j) := fun j => (f j).fintype
  let g : K × (∀ j, P j) → E := fun t => ∑ j, a t.1 j • (t.2 j).val.2
  apply (Set.finite_range g).subset
  rintro y ⟨k,_,z,hz,rfl⟩
  exact ⟨(k, fun j => ⟨(L j, z j), hz j⟩), rfl⟩

omit [Fintype K] [Nonempty K] in
theorem select_blocks (h : Critical a P L) (f : ∀ j, (P j).Finite) (v : E) :
    ∃ z : J → E, (∀ j, (L j, z j) ∈ P j) ∧
      ∀ j, ∀ q, (L j, q) ∈ P j → ⟪v, q⟫_ℝ ≤ ⟪v,z j⟫_ℝ := by
  classical
  have one (j : J) : ∃ x : E, (L j, x) ∈ P j ∧
      ∀ q, (L j, q) ∈ P j → ⟪v,q⟫_ℝ ≤ ⟪v,x⟫_ℝ := by
    let t := (f j).toFinset.filter fun p => p.1 = L j
    obtain ⟨x,hx⟩ := h.top j
    have ne : t.Nonempty := ⟨(L j,x), by simp [t,hx]⟩
    obtain ⟨⟨b,y⟩,hy,maxi⟩ := t.exists_max_image (fun p => ⟪v,p.2⟫_ℝ) ne
    simp [t] at hy
    obtain ⟨hy,rfl⟩ := hy
    exact ⟨y,hy,fun q hq => maxi (L j,q) (by simp [t,hq])⟩
  choose z hz cmp using one
  exact ⟨z,hz,cmp⟩

variable {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, ℕ → V j →L[ℝ] V j}

/-- Full cost through time n, still in natural units. -/
def total (a : K → J → ℝ) (T : ∀ j, ℕ → V j →L[ℝ] V j) (n : ℕ) :=
  univ.sup' univ_nonempty fun k => ∑ j, a k j * cost (T j) 0 n

theorem inner_weight (u : E) (z : J → E) (c : J → ℝ) :
    ⟪u, ∑ j, c j • z j⟫_ℝ = ∑ j, c j * ⟪u,z j⟫_ℝ := by
  change (innerₗ E u) _ = ∑ j, c j * (innerₗ E u) (z j)
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A pointwise lower comparison with a *constant* error. It also
detects strict products in the support when the convex hull contains zero. -/
theorem active_below (h : Critical a P L) (model : ∀ j, Bounds S (T j) (P j)) :
    ∀ y ∈ vectors a P L, ∃ C : ℝ, ∀ n : ℕ, ⟪S n,y⟫_ℝ ≤ total a T n + C := by
  rintro _ ⟨k,hk,z,hz,rfl⟩
  choose c hc using fun j => (model j).lower (L j,z j) (hz j)
  refine ⟨∑ j, a k j * c j, fun n => ?_⟩
  have lower : ∑ j, a k j * (n * L j + ⟪S n,z j⟫_ℝ) ≤
      ∑ j, a k j * (cost (T j) 0 n + c j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j n) (h.positive k j)
  have upper : ∑ j, a k j * cost (T j) 0 n ≤ total a T n :=
    le_sup' (fun i => ∑ j, a i j * cost (T j) 0 n) (mem_univ k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (a k _) (n:ℝ)] at lower
  rw [← mul_sum, show ∑ j, a k j * L j = 0 from hk, mul_zero, zero_add] at lower
  rw [inner_weight]
  exact lower.trans (add_le_add upper le_rfl)

def normalized (x : ℕ → ℝ) (n : ℕ) := x n / iteratedScale n

theorem active_dominates (h : Critical a P L) (model : ∀ j, Bounds S (T j) (P j)) :
    Dominates S (vectors a P L) (normalized (total a T)) := by
  intro y hy ε he
  obtain ⟨c,hc⟩ := active_below h model y hy
  have small := (tendsto_const_nhds (x := c)).div_atTop scale_top
  filter_upwards [scale_pos, small.eventually_lt_const he] with n hn le
  rw [scaled, real_inner_smul_left, ← div_eq_inv_mul, normalized]
  have b := div_le_div_of_nonneg_right (hc n) hn.le
  rw [add_div] at b
  exact b.trans (add_le_add le_rfl le.le)

theorem active_upper (h : Critical a P L) (model : ∀ j, Bounds S (T j) (P j)) :
    LineUpper S (vectors a P L) (normalized (total a T)) := by
  intro v r _ hr mesh b good
  obtain ⟨z,hz,maxi⟩ := select_blocks h (fun j => (model j).finite) v
  let d := fun j => ⟪v,z j⟫_ℝ
  have fit (j : J) : Fits (T j) r (L j) (d j) := by
    apply (model j).upper v r hr mesh
    rintro ⟨u,x⟩ hx
    refine ⟨h.maximal j _ hx, ?_⟩
    change u = L j → _
    rintro rfl
    exact maxi j _ hx
  have branch (k : K) : ∀ᶠ t in atTop,
      ∑ j, a k j * cost (T j) 0 (r t) ≤ b * iteratedScale (r t) := by
    have tie (e : weight a L k = 0) : weight a d k < b := by
      have w := good _ ⟨k,e,z,hz,rfl⟩
      rwa [inner_weight] at w
    obtain ⟨u,ub,le⟩ : ∃ u < b, (weight a L k = 0 → weight a d k ≤ u) := by
      by_cases e : weight a L k = 0
      · exact ⟨_, tie e, fun _ => le_rfl⟩
      exact ⟨b - 1, by linarith, fun z => (e z).elim⟩
    have sc := slope_compare (h.critical k) le
    let c := ∑ j, a k j
    have cp : 0 ≤ c := sum_nonneg (fun j _ => h.positive k j)
    let δ := (b-u) / (c+1)
    have hd : 0 < δ := div_pos (sub_pos.mpr ub) (by positivity)
    have gap : c * δ ≤ b-u := by
      have eq : δ * (c+1) = b-u := div_mul_cancel₀ _ (by positivity)
      linarith
    have all := eventually_all.mpr fun j => fit j _ hd
    filter_upwards [all, hr.eventually sc, hr.eventually scale_pos,
      hr.eventually (eventually_gt_atTop 0)] with t ht cmp pos pn
    have main : (r t:ℝ) * weight a L k + weight a d k * iteratedScale (r t) ≤
        u * iteratedScale (r t) := by
      have p := mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (r t))
      rw [slope_sum _ _ pn, slope_sum _ _ pn, mul_zero, zero_add] at p
      exact p
    calc
      _ ≤ ∑ j, a k j * ((r t:ℝ) * L j + d j * iteratedScale (r t) +
          δ * iteratedScale (r t)) := by
        apply sum_le_sum
        intro j _
        have s := ht j 0 (r t) (by omega)
        rw [slope_sum _ _ pn] at s
        exact mul_le_mul_of_nonneg_left s (h.positive k j)
      _ = (r t:ℝ) * weight a L k + weight a d k * iteratedScale (r t) +
          c * δ * iteratedScale (r t) := by
        simp only [weight, c, mul_add, sum_add_distrib, mul_sum, sum_mul]
        simp only [mul_assoc, mul_left_comm (a k _) (r t:ℝ)]
      _ ≤ _ := by linarith only [main, mul_le_mul_of_nonneg_right gap pos.le]
  filter_upwards [eventually_all.mpr branch, hr.eventually scale_pos] with t ht pos
  rw [normalized, div_le_iff₀ pos, total]
  exact sup'_le _ _ (fun k _ => ht k)

/-- Return-time sharp lower limit, including all ties and nonsplit nodes. -/
theorem sharp_return (h : Critical a P L) (model : ∀ j, Bounds S (T j) (P j))
    (walk : Strassen S) :
    Lower (normalized (total a T)) (-radius (vectors a P L)) :=
  at_radius (finite_vectors fun j => (model j).finite) h.nonempty walk
    (active_dominates h model) (active_upper h model)

end FlagRecovery.Barrier.Passage.Sharp
end
