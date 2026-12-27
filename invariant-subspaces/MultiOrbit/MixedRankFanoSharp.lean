module
public import MultiOrbit.MultiOrbitIrreducible
public import FractionalOrbit.CoordinateSharp

@[expose] public section

open Module
open DotExplore.Coordinates DotExplore.MultiOrbit DotExplore.SingleOrbit
namespace DotExplore.MixedFano

abbrev Point := Fin 6
abbrev Idx := Fin 4 ⊕ Fin 3
abbrev Move := Fin 3 × Fin 4

/-- The deleted-point Fano plane: the four surviving lines
are stars of K4, and the three punctured lines are its matchings. -/
def support : Idx→Finset Point
  | .inl a =>
    if a=0 then {0,2,4} else if a=1 then {0,3,5}
    else if a=2 then {1,2,5} else {1,3,4}
  | .inr a =>
    if a=0 then {0,1} else if a=1 then {2,3} else {4,5}

def primal (x : Idx) : Finset Point := Finset.univ \ support x

def rot (d : Fin 3) : Equiv.Perm Point := Equiv.addRight ⟨2*d.val,by omega⟩

def flips (j : Fin 4) : Equiv.Perm Point :=
  if j=0 then Equiv.refl _ else if j=1 then Equiv.swap 0 1 * Equiv.swap 2 3
  else if j=2 then Equiv.swap 0 1 * Equiv.swap 4 5 else Equiv.swap 2 3 * Equiv.swap 4 5

def moves (j : Move) : Equiv.Perm Point := rot j.1 * flips j.2

theorem support_distinct : Function.Injective support := by decide
theorem primal_distinct : Function.Injective primal := by decide

theorem primal_sizes : ∀ x : Idx, (primal x).card=3 ∨ (primal x).card=4 := by decide

theorem primal_pair : ∀ x y : Idx,(primal x).card-(primal x∩primal y).card≤2 := by decide

theorem primal_move_closed : ∀ j : Move,∀ x : Idx,∃ y : Idx,(primal x).image (moves j)=primal y := by decide

theorem moves_transitive : ∀ a b : Point,∃ j : Move,moves j a=b := by decide

abbrev Gen := Sum Move Point

def B (x : Idx) : Submodule ℚ (Point→ℚ) := coord (primal x)

noncomputable def T (i : Gen) : (Point→ℚ) ≃ₗ[ℚ] (Point→ℚ) :=
  LinearEquiv.ofBijective (actions moves i)
    ⟨actions_inj moves i,LinearMap.injective_iff_surjective.mp (actions_inj moves i)⟩

theorem B_injective : Function.Injective B := by
  intro x y he
  apply primal_distinct
  ext p
  constructor
  · intro hp
    have hh : axis p∈B x := axis_mem _ hp
    rw [he] at hh
    by_contra hn
    have hzero:=hh p hn
    simp [axis] at hzero
  · intro hp
    have hh : axis p∈B y := axis_mem _ hp
    rw [←he] at hh
    by_contra hn
    have hzero:=hh p hn
    simp [axis] at hzero

theorem B_closed (i : Gen) (x : Idx) : ∃ y,(B x).map (T i).toLinearMap=B y := by
  cases i with
  | inl j =>
    obtain ⟨y,hy⟩:=primal_move_closed j x
    exact ⟨y,by change (coord (primal x)).map (perm (moves j))=coord (primal y); rw [perm_coord,hy]⟩
  | inr p => exact ⟨x,double_coord _ _⟩

noncomputable def πFun (i : Gen) (x : Idx) : Idx := Classical.choose (B_closed i x)

theorem πFun_spec (i : Gen) (x : Idx) : (B x).map (T i).toLinearMap=B (πFun i x) :=
  Classical.choose_spec (B_closed i x)

theorem πFun_injective (i : Gen) : Function.Injective (πFun i) := by
  intro x y h
  apply B_injective
  have he : (B x).map (T i).toLinearMap=(B y).map (T i).toLinearMap := by
    rw [πFun_spec,πFun_spec,h]
  have hh:=congrArg (Submodule.comap (T i).toLinearMap) he
  simpa [Submodule.comap_map_eq_of_injective (T i).injective] using hh

noncomputable def π (i : Gen) : Equiv.Perm Idx :=
  Equiv.ofBijective (πFun i) ⟨πFun_injective i,Finite.surjective_of_injective (πFun_injective i)⟩

theorem family_equivariant (i : Gen) (x : Idx) :
    (B x).map (T i).toLinearMap=B (π i x) := πFun_spec i x

theorem family_irreducible : irreducible (fun i=>(T i).toLinearMap) := by
  intro H hH
  by_cases he : H=⊥
  · exact Or.inl he
  · exact Or.inr (transitive_invariant_top moves moves_transitive H hH he)

theorem family_pair : ∀ x y : Idx,dist (B x) (B y)≤2 := by
  intro x y
  unfold B dist
  rw [coord_dim,coord_inter_dim]
  exact primal_pair x y

theorem family_rank_witness :
    finrank ℚ (B (.inl 0))=3 ∧ finrank ℚ (B (.inr 0))=4 := by
  unfold B
  rw [coord_dim,coord_dim]
  decide

/-- Actual rational linear mixed-rank sharpness: all invariant H meeting
the one-sided k=2 condition must be zero; the maximum reverse distance
is exactly 4. The same 6-dimensional example is equivariant under a
family of genuine invertible operators, not only set-theoretic incidence. -/
theorem mixed_fano_sharp :
    (∀ i x,(B x).map (T i).toLinearMap=B (π i x)) ∧
    irreducible (fun i=>(T i).toLinearMap) ∧
    (∀ x y,dist (B x) (B y)≤2) ∧
    (∃ x y,finrank ℚ (B x)=3 ∧ finrank ℚ (B y)=4) ∧
    (∀ H : Submodule ℚ (Point→ℚ),(∀ i,H.map (T i).toLinearMap≤H) →
      (∀ x,dist H (B x)≤2) →
      H=⊥ ∧ (∃ x,dist (B x) H=4) ∧ ∀ x,dist (B x) H≤4) := by
  refine ⟨family_equivariant,family_irreducible,family_pair,⟨.inl 0,.inr 0,family_rank_witness⟩,?_⟩
  intro H hi ha
  rcases family_irreducible H hi with h|h
  · subst H
    refine ⟨rfl,⟨.inr 0,?_⟩,fun x=>?_⟩
    · unfold dist
      rw [inf_bot_eq,finrank_bot,Nat.sub_zero]
      exact family_rank_witness.2
    · unfold dist
      rw [inf_bot_eq,finrank_bot,Nat.sub_zero]
      unfold B
      rw [coord_dim]
      rcases primal_sizes x with h|h <;> omega
  · have hh:=ha (.inl 0)
    rw [h] at hh
    unfold dist at hh
    rw [top_inf_eq,finrank_top,family_rank_witness.1,Module.finrank_fintype_fun_eq_card] at hh
    norm_num at hh

end DotExplore.MixedFano

end
