import TiedSingularity

/-! A trace test avoiding a uniqueness assumption on active affine
prices. One strict gap anywhere between the rates suffices. -/
noncomputable section
open FlagRecovery.Barrier.Passage Set
namespace Critical.Selected

variable {d : ℕ}

theorem cheaper_than_average (q : Fin d) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1)
    (small : level q θ < d) {a : Fin d → ℝ} (diff : ∃ i j, a i ≠ a j)
    {h : ℝ} (paid : IsLeast (pay q θ a '' univ) h) :
    h*d < level q θ * ∑ i, a i := by
  let x := lastSide q a
  let s := level q θ
  have s0 : 0 < s := level_pos q ht
  have gap : 0 < (d:ℝ)-s := sub_pos.mpr small
  let cost i := s * (a i-x) + d * max 0 (x-a i)
  have nn (i : Fin d) : 0 ≤ cost i := by
    have z := mul_nonneg gap.le (le_max_left 0 (x-a i))
    have b := mul_le_mul_of_nonneg_left (le_max_right 0 (x-a i)) s0.le
    unfold cost
    linarith
  have ne : ∃ i, a i ≠ x := by
    by_contra! all
    obtain ⟨i,j,hij⟩ := diff
    exact hij ((all i).trans (all j).symm)
  obtain ⟨i,hi⟩ := ne
  have pos : 0 < cost i := by
    unfold cost
    rcases hi.lt_or_gt with b|b
    · rw [max_eq_right (sub_nonneg.mpr b.le)]
      linarith [mul_pos gap (sub_pos.mpr b)]
    · rw [max_eq_left (sub_nonpos.mpr b.le),mul_zero,add_zero]
      exact mul_pos s0 (sub_pos.mpr b)
  have strict : 0 < ∑ i, cost i :=
    Finset.sum_pos' (fun i _ => nn i) ⟨i,Finset.mem_univ _,pos⟩
  have eq : h = s*x - excess a x := paid.unique (dual_identity q ht a)
  rw [eq]
  change (s*x - ∑ i, max 0 (x-a i)) * d < s * ∑ i, a i
  simp only [cost,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  linarith

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

theorem trace_exclusion {A : Type*} (u : A → V) (L : V →ᵃ[ℝ] E)
    (mean total : V →ₗ[ℝ] ℝ) (tr : V) {m : A → ℝ} {b s : ℝ}
    (fixed : ∀ i, total (u i) = s) (agrees : ∀ i, mean (u i) = m i)
    (lower : b * total tr ≠ s * mean tr)
    (rigid : ∀ x, L x = 0 → ∃ t : ℝ, x = t • tr) :
    0 ∉ convexHull ℝ ((L ∘ u) '' {i ∈ univ | m i = b}) := by
  rw [image_comp,← L.image_convexHull]
  rintro ⟨x,hx,h0⟩
  have same (f : V →ₗ[ℝ] ℝ) (w : ℝ) (eq : ∀ i, m i = b → f (u i) = w) : f x = w := by
    apply Ties.face_eq (s := univ)
    apply convexHull_mono _ hx
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨mem_univ _,eq i hi.2⟩
  have c1 := same total s fun i _ => fixed i
  have c2 := same mean b fun i h => (agrees i).trans h
  obtain ⟨t,rfl⟩ := rigid x h0
  apply lower
  rw [← c1,← c2,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem point_exclusion (q : Fin d) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1)
    (small : level q θ < d) {a : Fin d → ℝ} (diff : ∃ i j, a i ≠ a j)
    {h : ℝ} (paid : IsLeast (pay q θ a '' univ) h)
    (u : Equiv.Perm (Fin d) → V) (L : V →ᵃ[ℝ] E)
    (mean total : V →ₗ[ℝ] ℝ) (tr : V) (arity : total tr = d)
    (sum : mean tr = ∑ i, a i)
    (fixed : ∀ σ, total (u σ) = level q θ)
    (agrees : ∀ σ, mean (u σ) = pay q θ a σ)
    (rigid : ∀ x, L x = 0 → ∃ t : ℝ, x = t • tr) :
    0 ∉ convexHull ℝ ((L ∘ u) '' {σ ∈ univ | pay q θ a σ = h}) := by
  apply trace_exclusion u L mean total tr fixed agrees _ rigid
  rw [arity,sum]
  exact (cheaper_than_average q ht small diff paid).ne

end Critical.Selected
