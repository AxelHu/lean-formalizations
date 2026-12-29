import SharpBranches
import SharpClock

/-!
## Uniform endpoint comparisons and the zero-radius obstruction

One side of the cocycle approximation has a deterministic error bound,
uniform in the word and in the initial line. Positivity of the weights then
allows the use of a convex combination directly on random prefixes.
No evaluation of a bounded correction on a periodic orbit is needed.
-/

noncomputable section
open Filter Topology InnerProductSpace MeasureTheory Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω I E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Ω → ℕ → E} {w : Ω → ℕ → I}
  {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}
  {P U : Set (ℝ × E)}

theorem prod_map (T : I → V →L[ℝ] V) {A : Type*} (f : A → I) (u : List A) :
    prodOp (T ∘ f) u = prodOp T (u.map f) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.map_cons, prodOp, ih, Function.comp_apply]

/-- The additive comparison at a single endpoint is independent of the
sample, while the negligible path errors may depend on the sample. -/
structure Family (μ : Measure Ω) (S : Ω → ℕ → E) (w : Ω → ℕ → I)
    (T : I → V →L[ℝ] V) (P : Set (ℝ × E)) : Prop where
  path : ∀ᵐ x ∂μ, Bounds (S x) (T ∘ w x) P
  endpoint : ∀ p ∈ P, ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ n : ℕ,
    n * p.1 + ⟪S x n,p.2⟫_ℝ ≤ cost (T ∘ w x) 0 n + C

variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

theorem Family.join (e : Extension T R Q)
    (inj : ∀ i, Function.Injective (T i)) (env : ∀ᵐ x ∂μ, Envelope (T ∘ w x))
    (l : Family μ S w R P) (q : Family μ S w Q U) :
    Family μ S w T (P ∪ U) where
  path := by
    filter_upwards [env,l.path,q.path] with x hx hl hq
    exact Bounds.join (e.reindex (w x)) (fun i => inj (w x i)) hx hl hq
  endpoint p hp := by
    obtain ⟨C,hc,cmp⟩ := e.compare_norms
    rcases hp with h | h
    · obtain ⟨D,hd⟩ := l.endpoint p h
      refine ⟨Real.log C + D, ?_⟩
      filter_upwards [hd,l.path] with x hx hR
      intro n
      refine (hx n).trans ?_
      rw [← add_assoc]
      apply add_le_add _ le_rfl
      exact lift_cost (T := T ∘ w x) (fun i => inj (w x i)) hR.injective hc (fun u => by
        rw [prod_map, prod_map]; exact (cmp _).1) n
    · obtain ⟨D,hd⟩ := q.endpoint p h
      refine ⟨Real.log C + D, ?_⟩
      filter_upwards [hd,q.path] with x hx hQ
      intro n
      refine (hx n).trans ?_
      rw [← add_assoc]
      apply add_le_add _ le_rfl
      exact lift_cost (T := T ∘ w x) (fun i => inj (w x i)) hQ.injective hc (fun u => by
        rw [prod_map, prod_map]; exact (cmp _).2) n

section Product

variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty K]
    {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {A : ∀ j, I → W j →L[ℝ] W j}
    {B : J → Set (ℝ × E)} {a : K → J → ℝ} {L : J → ℝ}

def sample (a : K → J → ℝ) (A : ∀ j, I → W j →L[ℝ] W j)
    (w : Ω → ℕ → I) (x : Ω) := total a (fun j => A j ∘ w x)

theorem uniform_active (tie : Critical a B L) (fam : ∀ j, Family μ S w (A j) (B j)) :
    ∀ y ∈ vectors a B L, ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ n : ℕ,
      ⟪S x n,y⟫_ℝ ≤ sample a A w x n + C := by
  rintro _ ⟨k,hk,z,hz,rfl⟩
  choose c hc using fun j => (fam j).endpoint (L j,z j) (hz j)
  refine ⟨∑ j, a k j * c j, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with x hx
  intro n
  have lower : ∑ j, a k j * (n * L j + ⟪S x n,z j⟫_ℝ) ≤
      ∑ j, a k j * (cost (A j ∘ w x) 0 n + c j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j n) (tie.positive k j)
  have upper : ∑ j, a k j * cost (A j ∘ w x) 0 n ≤ sample a A w x n :=
    le_sup' (fun i => ∑ j, a i j * cost (A j ∘ w x) 0 n) (mem_univ k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (a k _) (n:ℝ)] at lower
  rw [← mul_sum, show ∑ j, a k j * L j = 0 from hk, mul_zero, zero_add] at lower
  rw [inner_weight]
  exact lower.trans (add_le_add upper le_rfl)

variable [IsProbabilityMeasure μ]

/-- If the distance vanishes, all return products have a common
deterministic lower bound on a set of full probability. -/
theorem bounded_of_zero (tie : Critical a B L) (fam : ∀ j, Family μ S w (A j) (B j))
    (zero : radius (vectors a B L) = 0) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ n, -C ≤ sample a A w x n := by
  classical
  have fin : ∀ j, (B j).Finite := fun j => (fam j).path.exists.choose_spec.finite
  let Y := vectors a B L
  letI : Fintype Y := (finite_vectors (a := a) (L := L) fin).fintype
  obtain ⟨z,hz,eq,_⟩ := radius_projection (finite_vectors fin) tie.nonempty
  have z0 := norm_eq_zero.mp (eq.trans zero)
  subst z
  choose c hc using fun y : Y => uniform_active tie fam y.val y.property
  let C := ∑ y : Y, |c y|
  refine ⟨C, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with x hx
  intro n
  have incl : Y ⊆ {z : E | (innerₗ E (S x n)) z ≤ sample a A w x n + C} := by
    intro y hy
    let t : Y := ⟨y,hy⟩
    have b : |c t| ≤ C := single_le_sum (f := fun i => |c i|) (fun _ _ =>
      abs_nonneg _) (mem_univ t)
    exact (hx t n).trans (add_le_add le_rfl ((le_abs_self _).trans b))
  have q : ⟪S x n,0⟫_ℝ ≤ sample a A w x n + C :=
    convexHull_min incl (convex_halfSpace_le (innerₗ E (S x n)).isLinear _) hz
  rw [inner_zero_right] at q
  linarith

/-- A positive probability of a deep prefix for every prescribed depth
excludes a zero distance. -/
theorem positive_of_cylinders (tie : Critical a B L)
    (fam : ∀ j, Family μ S w (A j) (B j))
    (deep : ∀ C : ℝ, ∃ᶠ x in ae μ, ∃ n, sample a A w x n < -C) :
    0 < radius (vectors a B L) := by
  by_contra! bad
  obtain ⟨C,hC⟩ := bounded_of_zero tie fam (le_antisymm bad (radius_nonneg _))
  obtain ⟨_,⟨n,hn⟩,all⟩ := ((deep C).and_eventually hC).exists
  exact hn.not_ge (all n)

omit [IsProbabilityMeasure μ] in
/-- The almost-sure lower limit with the clock normalization. -/
theorem on_clock {F : Ω → ℕ → ℝ} {t : Ω → ℕ → ℕ} {c : ℝ}
    (tie : Critical a B L) (fam : ∀ j, Family μ S w (A j) (B j))
    (walk : ∀ᵐ x ∂μ, Strassen (S x)) (hc : 0 < c)
    (times : ∀ᵐ x ∂μ, Tendsto (t x) atTop atTop)
    (rate : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (t x n : ℝ) / n) atTop (𝓝 c))
    (down : ∀ᵐ x ∂μ, Downward (F x) (t x))
    (link : ∀ᵐ x ∂μ, ∀ n, F x (t x n) = sample a A w x n) :
    ∀ᵐ x ∂μ, Lower (normalized (F x)) (-radius (vectors a B L) / Real.sqrt c) := by
  have all := ae_all_iff.mpr (fun j => (fam j).path)
  filter_upwards [all, walk, times, rate, down, link] with x model path tm speed gaps eq
  apply Lower.clock (neg_nonpos.mpr (radius_nonneg _)) tm hc speed gaps
  simp only [eq]
  exact sharp_return tie model path

end Product
end FlagRecovery.Barrier.Passage.Sharp
end
