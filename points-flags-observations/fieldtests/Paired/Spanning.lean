import Paired.Regular

/-! # A nonresonant symmetry and spanning from linear density -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section FullTest

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis ι ℝ E} {W : Type*} [MeasurableSpace W] {p : Measure W}
    {A : W → Endo E} {K : Submodule ℝ (Field E)}

/-- The test may use inverses. The density hypothesis concerns only forward words. -/
theorem full.test (hf : full e p A) (h : ∀ᵐ w ∂p, admissible K (A w)) :
    ∃ a d : Endo E, ∃ z : E, (∀ x, a (d x) = x) ∧ separated a d ∧ stable K a d z := by
  let s := {w | admissible K (A w)}
  obtain ⟨dense,x,a,ha,hx⟩ := hf s h
  have hw {L : Endo E} (hL : L ∈ Submonoid.closure (A '' s)) : admissible K L := by
    apply admissible.words _ hL
    rintro _ ⟨w,hw,rfl⟩
    exact hw
  have hid := central_point e K dense (fun y hy ↦ by
    obtain ⟨b,hb⟩ := hy
    exact ⟨b,hw hb⟩) (hw hx)
  by_contra hn
  apply witness_nonzero e ha
  apply hid _ (witness_regular e a)
  intro y hy
  by_contra h₁
  obtain ⟨b,hb⟩ := admissible.acts hy (scaled_left e y a)
  exact hn ⟨_,_,b,scaled_left e y a,(witness_spec e a y).mp h₁,hb⟩

end FullTest

section ShearOrbit

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis ι ℝ E} {S : Submodule ℝ E}

lemma poly.mem {X I : Type*} {c : X → I → ℝ} {f : X → E} {s : Set X}
    (h : poly c f) (hs : ∀ x ∈ s, f x ∈ S) {y : X} (hy : y ∈ Zcl c s) :
    f y ∈ S := by
  let q := Module.finBasis ℝ (E ⧸ S)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (f y) = 0
  apply q.ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply]
  apply hy _ (h ((q.coord i).comp S.mkQ))
  intro x hx
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero S).mpr (hs x hx),map_zero]

lemma shear_action (e : Module.Basis ι ℝ E) {i j : ι} (h : i ≠ j) (v : E) :
    scaled e (shear i j h 1) 0 v = v + e.repr v j • e i := by
  rw [scaled_apply,Real.exp_zero,one_smul]
  change (Matrix.toLin e e (1+Matrix.single i j 1)) v = _
  rw [map_add,LinearMap.add_apply,Matrix.toLin_one,LinearMap.id_apply,
    Matrix.toLin_apply,Matrix.single_mulVec,one_mul]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Function.update_self]
  · intro k _ hk
    rw [Function.update_of_ne hk,Pi.zero_apply,zero_smul]
  · simp

lemma shear_orbit {v : E} (hv : v ≠ 0) (hS : v ∈ S)
    (h : ∀ x : SLg ι, scaled e x 0 v ∈ S) : S = ⊤ := by
  obtain ⟨j,hj⟩ : ∃ j, e.repr v j ≠ 0 := by
    by_contra! he
    exact hv (e.ext_elem fun i ↦ by rw [he,map_zero,Finsupp.zero_apply])
  have hh (i : ι) (hi : i ≠ j) : e i ∈ S := by
    have hu := h (shear i j hi 1)
    rw [shear_action] at hu
    simpa only [smul_smul,inv_mul_cancel₀ hj,one_smul] using
      S.smul_mem (e.repr v j)⁻¹ (S.add_mem_iff_right hS |>.mp hu)
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hij : i = j
  · subst i
    have hm : e.repr v j • e j ∈ S := by
      have he := Finset.sum_erase_add Finset.univ (fun k ↦ e.repr v k • e k)
        (Finset.mem_univ j)
      rw [e.sum_repr] at he
      apply (S.add_mem_iff_right (Submodule.sum_mem S fun k hk ↦
        S.smul_mem (e.repr v k) (hh k (Finset.mem_erase.mp hk).1))).mp
      exact he.symm ▸ hS
    simpa only [smul_smul,inv_mul_cancel₀ hj,one_smul] using S.smul_mem (e.repr v j)⁻¹ hm
  · exact hh i hij

end ShearOrbit

section Spanning

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis ι ℝ E} {W : Type*} [MeasurableSpace W] {p : Measure W}
    {A : W → Endo E}

omit [FiniteDimensional ℝ E] in
lemma preserve {S : Submodule ℝ E} {T : Set (Endo E)}
    (h : ∀ L ∈ T, ∀ y ∈ S, L y ∈ S)
    {L : Endo E} (hL : L ∈ Submonoid.closure T) :
    ∀ y ∈ S, L y ∈ S :=
  Submonoid.closure_induction (motive := fun L _ ↦ ∀ y ∈ S, L y ∈ S) h
    (fun _ hy ↦ hy) (fun _ _ _ _ f g y hy ↦ f _ (g y hy)) hL

lemma full.irr (hf : full e p A) : irreducible p A := by
  intro S hS
  by_cases hb : S = ⊥
  · exact .inl hb
  right
  rw [S.eq_bot_iff] at hb
  push Not at hb
  obtain ⟨v,hv,h₀⟩ := hb
  let s := {w | ∀ y ∈ S, A w y ∈ S}
  have hd := (hf s hS).1
  have hw : ∀ L ∈ A '' s, ∀ y ∈ S, L y ∈ S := by
    rintro _ ⟨w,hw,rfl⟩
    exact hw
  let T : Endo E →ₗ[ℝ] E :=
    { toFun := fun L ↦ L v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp : poly entries (fun x : SLg ι ↦ scaled e x 0 v) :=
    (poly_scaled e (x := id) 0 (fun i j ↦ .coord (i,j))).post T
  apply shear_orbit (e := e) h₀ hv
  intro x
  apply hp.mem _ (hd x)
  rintro y ⟨a,ha⟩
  have hy := S.smul_mem (Real.exp a)⁻¹ (preserve hw ha v hv)
  rw [scaled_apply,smul_smul,inv_mul_cancel₀ (Real.exp_pos a).ne',one_smul] at hy
  rwa [scaled_apply,Real.exp_zero,one_smul]

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {z n : X → F}

/-- No use of the affine entropy or dimension formulas. -/
theorem Action.span (m : Action p μ z n) {e : Module.Basis ι ℝ F}
    (hu : ∀ x, ‖n x‖ = 1) (hf : full e p m.A)
    (hn : ∀ c, ¬∀ᵐ w ∂p, m.A w c+m.trans w = c) :
    ∀ H, (∀ᵐ x ∂μ, incidence H (z x) (n x) = 0) → H = 0 := by
  have hi := m.invariant hu
  have hh : ∀ᵐ w ∂p, admissible (invisible μ z n) (m.A w) :=
    hi.mono fun w hw ↦ ⟨_,_,m.left w,hw⟩
  exact fun H hH ↦ rigidity hf.irr m.left hn (constants_proper hu)
    hi (hf.test hh) H (invisible_iff.mpr hH)

end

end Spanning

end Paired
end
