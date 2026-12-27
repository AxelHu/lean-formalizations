module
public import AdaptiveWords.Step
public import Mathlib.LinearAlgebra.Pi

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Coordinates
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The actual coordinate submodule over the rational field. -/
def coord (S : Finset P) : Submodule ℚ (P → ℚ) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    exact add_eq_zero_iff_eq_neg.mpr (by rw [hx i hi, hy i hi]; simp)
  smul_mem' := by
    intro a x hx i hi
    simp [hx i hi]

omit [Fintype P] [DecidableEq P] in
theorem mem_coord (S : Finset P) (x : P → ℚ) :
    x∈coord S ↔ ∀ i∉S, x i=0 := Iff.rfl

omit [Fintype P] [DecidableEq P] in
theorem coord_mono {S R : Finset P} (h : S⊆R) : coord S≤coord R :=
  fun _ hx i hi => hx i (fun hs => hi (h hs))

omit [Fintype P] [DecidableEq P] in
theorem coord_empty : coord (∅ : Finset P) = ⊥ := by
  ext x
  rw [mem_coord, Submodule.mem_bot]
  constructor
  · intro h; ext i; exact h i (by simp)
  · rintro rfl; simp

omit [Fintype P] in
theorem coord_inf (S R : Finset P) : coord S⊓coord R = coord (S∩R) := by
  ext x
  rw [Submodule.mem_inf, mem_coord, mem_coord, mem_coord]
  constructor
  · rintro ⟨hs,hr⟩ i hi
    by_cases h : i∈S
    · exact hr i (fun hh => hi (Finset.mem_inter.mpr ⟨h,hh⟩))
    · exact hs i h
  · intro h
    exact ⟨fun i hi => h i (fun hh => hi (Finset.mem_inter.mp hh).1),
      fun i hi => h i (fun hh => hi (Finset.mem_inter.mp hh).2)⟩

noncomputable def restrictCoord (S : Finset P) : coord S ≃ₗ[ℚ] (S → ℚ) where
  toFun x i := x.1 i.1
  invFun y := ⟨fun i => if h : i∈S then y ⟨i,h⟩ else 0, by
    intro i hi
    simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i∈S
    · simp [hi]
    · simp [hi, x.2 i hi]
  right_inv y := by funext i; simp [i.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype P] in
theorem coord_dim (S : Finset P) : finrank ℚ (coord S)=S.card := by
  rw [(restrictCoord S).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

omit [Fintype P] in
theorem coord_inter_dim (S R : Finset P) :
    finrank ℚ (coord S⊓coord R : Submodule ℚ (P→ℚ)) = (S∩R).card := by
  rw [coord_inf,coord_dim]

def axis (i : P) : P→ℚ := Pi.single i 1

omit [Fintype P] in
theorem axis_mem (S : Finset P) {i : P} (hi : i∈S) : axis i∈coord S := by
  intro j hj
  exact Pi.single_eq_of_ne (fun eq => hj (by simpa [eq] using hi)) _

/-- A permutation acts by actual coordinate reindexing. -/
def perm (e : Equiv.Perm P) : (P→ℚ) →ₗ[ℚ] (P→ℚ) :=
  (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap

omit [Fintype P] [DecidableEq P] in
theorem perm_apply (e : Equiv.Perm P) (x : P→ℚ) (i : P) :
    perm e x i=x (e.symm i) := rfl

omit [Fintype P] [DecidableEq P] in
theorem perm_injective (e : Equiv.Perm P) : Function.Injective (perm e) :=
  (LinearEquiv.funCongrLeft ℚ ℚ e.symm).injective

omit [Fintype P] in
theorem image_mem_iff (e : Equiv.Perm P) (S : Finset P) (i : P) :
    i∈S.image e ↔ e.symm i∈S := by
  constructor
  · rintro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨e.symm i,hi,e.apply_symm_apply i⟩

omit [Fintype P] in
theorem perm_coord (e : Equiv.Perm P) (S : Finset P) :
    (coord S).map (perm e)=coord (S.image e) := by
  ext y
  rw [Submodule.mem_map, mem_coord]
  constructor
  · rintro ⟨x,hx,rfl⟩ i hi
    rw [perm_apply]
    exact hx _ (fun hh => hi ((image_mem_iff e S i).mpr hh))
  · intro hy
    let x := perm e.symm y
    have hx : x∈coord S := by
      intro i hi
      change y (e i)=0
      exact hy _ (fun hh => hi (by simpa using (image_mem_iff e S (e i)).mp hh))
    refine ⟨x,hx,?_⟩
    funext i
    change y (e (e.symm i))=y i
    simp

omit [Fintype P] in
theorem perm_axis (e : Equiv.Perm P) (i : P) : perm e (axis i)=axis (e i) := by
  funext j
  simp only [perm_apply,axis,Pi.single_apply]
  by_cases h : j=e i
  · simp [h]
  · simp [h,show e.symm j≠i by intro hh; apply h; simpa using congrArg e hh]

/-- Individual-coordinate doubling, not an abstract support relation. -/
def double (i : P) : (P→ℚ) →ₗ[ℚ] (P→ℚ) where
  toFun x j := if j=i then 2*x j else x j
  map_add' x y := by funext j; by_cases h : j=i <;> simp [h,mul_add]
  map_smul' a x := by funext j; by_cases h : j=i <;> simp [h,mul_left_comm]

omit [Fintype P] in
theorem double_injective (i : P) : Function.Injective (double i) := by
  intro x y h
  funext j
  have hh := congrFun h j
  by_cases heq : j=i
  · change (if j=i then 2*x j else x j)=(if j=i then 2*y j else y j) at hh
    simp [heq] at hh
    simpa [heq] using hh
  · simpa [double,heq] using hh

omit [Fintype P] in
theorem double_coord (S : Finset P) (i : P) : (coord S).map (double i)=coord S := by
  ext y
  rw [Submodule.mem_map,mem_coord]
  constructor
  · rintro ⟨x,hx,rfl⟩ j hj
    have hh := hx j hj
    by_cases heq : j=i
    · subst j; simp [double,hh]
    · simp [double,heq,hh]
  · intro hy
    let x (j : P) : ℚ := if j=i then y j/2 else y j
    have hx : x∈coord S := by
      intro j hj
      simp [x,hy j hj]
    refine ⟨x,hx,?_⟩
    funext j
    by_cases heq : j=i
    · simp [double,x,heq]; ring
    · simp [double,x,heq]

omit [Fintype P] in
theorem double_sub (i : P) (x : P→ℚ) : double i x-x=(x i) • axis i := by
  funext j
  by_cases heq : j=i
  · subst j
    simp [double,axis]
    ring
  · simp [double,axis,heq]

theorem all_axes_top (H : Submodule ℚ (P→ℚ)) (h : ∀ i, axis i∈H) : H=⊤ := by
  apply top_unique
  intro x _
  have heq : (∑ i : P, x i • axis i) = x := by
    funext j
    simp [axis,Pi.single_apply,Finset.sum_ite_eq]
  rw [← heq]
  exact H.sum_mem (fun i _ => H.smul_mem _ (h i))

/-- The actual generators: permutations, together with every individual
doubling. Transitivity forces every nonzero common invariant subspace to
be the full space. -/
def actions {J : Type*} (G : J → Equiv.Perm P) : Sum J P → (P→ℚ) →ₗ[ℚ] (P→ℚ)
  | Sum.inl j => perm (G j)
  | Sum.inr p => double p

omit [Fintype P] in
theorem actions_inj {J : Type*} (G : J → Equiv.Perm P) (i : Sum J P) :
    Function.Injective (actions G i) := by
  cases i with
  | inl j => exact perm_injective _
  | inr p => exact double_injective _

theorem transitive_invariant_top {J : Type*} (G : J → Equiv.Perm P)
    (htrans : ∀ a b : P, ∃ j, G j a=b)
    (H : Submodule ℚ (P→ℚ)) (hinv : ∀ i, H.map (actions G i)≤H)
    (hne : H≠⊥) : H=⊤ := by
  obtain ⟨x,hx,hxn⟩ := (Submodule.ne_bot_iff H).mp hne
  have he : ∃ i, x i≠0 := by
    by_contra! h
    exact hxn (funext h)
  obtain ⟨i,hi⟩ := he
  have hd : double i x∈H := hinv (Sum.inr i) (Submodule.mem_map_of_mem hx)
  have hh := H.sub_mem hd hx
  rw [double_sub] at hh
  have ha := H.smul_mem (x i)⁻¹ hh
  rw [smul_smul,inv_mul_cancel₀ hi,one_smul] at ha
  apply all_axes_top H
  intro p
  obtain ⟨j,hj⟩ := htrans i p
  have hm := hinv (Sum.inl j) (Submodule.mem_map_of_mem ha)
  change perm (G j) (axis i)∈H at hm
  simpa [perm_axis,hj] using hm

end DotExplore.Coordinates

end
