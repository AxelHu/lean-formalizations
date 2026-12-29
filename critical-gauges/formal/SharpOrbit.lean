import SharpExtension
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.GroupTheory.Index

/-!
## Detecting an invariant flag by a finite orbit

A finite union invariant under invertible positive generators gives a
finite orbit of a proper subspace. Its stabilizer in the group generated
by those letters has finite index. Its topological closure still preserves
the subspace, without an algebraic-group hypothesis.
-/

noncomputable section
open Module Topology
namespace FlagRecovery.Barrier.Passage.Sharp
open Irreducible

variable {Γ X D V : Type*} [Group Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a finite invariant subset every invertible generator acts by a
permutation. This also applies to a finite set of reachable cosets. -/
theorem finite_action (a : Γ → X → X) (one : ∀ x, a 1 x = x)
    (mul : ∀ g h x, a (g*h) x = a g (a h x)) {U : Set X}
    (fin : U.Finite) (f : D → Γ) (pos : ∀ i x, x ∈ U → a (f i) x ∈ U) :
    ∀ g ∈ Subgroup.closure (Set.range f), ∀ x ∈ U, a g x ∈ U := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    exact pos i
  | one => intro x hx; rwa [one]
  | mul g h _ _ l r =>
    intro x hx
    rw [mul]
    exact l _ (r x hx)
  | inv g _ ih =>
    intro x hx
    letI : Finite U := fin
    let u : U → U := fun y => ⟨a g y.val, ih y.val y.property⟩
    have inj : Function.Injective u := by
      intro y z eq
      have h : a g y.val = a g z.val := congrArg Subtype.val eq
      apply Subtype.ext
      simpa only [← mul,inv_mul_cancel,one] using congrArg (a g⁻¹) h
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
    have e : a g y.val = x := congrArg Subtype.val hy
    rw [← e,← mul,inv_mul_cancel,one]
    exact y.property

def Strong (T : D → V →L[ℝ] V) :=
  ∀ F : Set (Submodule ℝ V), F.Finite → (∀ W ∈ F, W ≠ ⊤) →
    (∀ i x, x ∈ covered F → T i x ∈ covered F) → ∀ W ∈ F, W = ⊥

variable [FiniteDimensional ℝ V] {T : D → V →L[ℝ] V}

theorem finite_orbit (inj : ∀ i, Function.Injective (T i)) (bad : ¬ Strong T) :
    ∃ W : Submodule ℝ V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ (trips T W).Finite := by
  unfold Strong at bad
  push Not at bad
  obtain ⟨F,fin,proper,stable,X,hX,nz⟩ := bad
  obtain ⟨W,hW,top⟩ := Set.exists_max_image F (fun U => finrank ℝ U) fin ⟨X,hX⟩
  have nw : W ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp
    (finrank_pos_iff.mp ((finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr nz)).trans_le
      (top X hX)))
  refine ⟨W,nw,proper _ hW, fin.subset ?_⟩
  rintro _ ⟨w,rfl⟩
  have keep (u : List D) (x : V) (hx : x ∈ covered F) : prodOp T u x ∈ covered F := by
    induction u generalizing x with
    | nil => exact hx
    | cons i u ih => exact ih _ (stable i x hx)
  have incl : (visit T w W : Set V) ⊆ covered F := by
    rintro _ ⟨x,hx,rfl⟩
    exact keep w x ⟨W,hW,hx⟩
  obtain ⟨Y,hY,le⟩ := covered_by_one _ fin incl
  have eq : visit T w W = Y := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) ((top Y hY).trans_eq (visit_dim inj w W).symm))
  change visit T w W ∈ F
  rwa [eq]

variable (ρ : Γ →* (V →L[ℝ] V))

omit [FiniteDimensional ℝ V] in
theorem action_inj (g : Γ) : Function.Injective (ρ g) := by
  intro x y h
  simpa only [← ContinuousLinearMap.mul_apply,← map_mul,inv_mul_cancel,map_one,
    ContinuousLinearMap.one_apply] using congrArg (ρ g⁻¹) h

def move (g : Γ) (W : Submodule ℝ V) := W.map (ρ g).toLinearMap

omit [FiniteDimensional ℝ V] in
theorem move_one (W : Submodule ℝ V) : move ρ 1 W = W := by
  rw [move,map_one]; exact Submodule.map_id _

omit [FiniteDimensional ℝ V] in
theorem move_mul (g h : Γ) (W : Submodule ℝ V) :
    move ρ (g*h) W = move ρ g (move ρ h W) := by
  unfold move
  rw [map_mul]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨ρ h v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

abbrev moveAction : MulAction Γ (Submodule ℝ V) where
  smul := move ρ
  one_smul := move_one ρ
  mul_smul := move_mul ρ

omit [FiniteDimensional ℝ V] in
theorem orbit_closed (f : D → Γ) {W : Submodule ℝ V}
    (fin : (trips (ρ ∘ f) W).Finite) :
    ∀ g ∈ Subgroup.closure (Set.range f), move ρ g W ∈ trips (ρ ∘ f) W := by
  have keep (i) (U : Submodule ℝ V) (h : U ∈ trips (ρ ∘ f) W) :
      move ρ (f i) U ∈ trips (ρ ∘ f) W := by
    have e : visit (ρ ∘ f) [i] U = move ρ (f i) U := by simp [visit,move,prodOp]
    exact e ▸ visit_stays h [i]
  exact fun g hg => finite_action (move ρ) (move_one ρ) (move_mul ρ)
    fin f keep g hg W (trip_self _ _)

theorem index_lift (H : Subgroup Γ) [H.FiniteIndex] (K : Subgroup H) [K.FiniteIndex] :
    (K.map H.subtype).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
  exact mul_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance)
    (Subgroup.finiteIndex_iff.mp inferInstance)

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

def HasCut :=
  ∃ (H : Subgroup Γ) (W : Submodule ℝ V), H.FiniteIndex ∧ IsClosed (H : Set Γ) ∧
    W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ H, ∀ x ∈ W, ρ g x ∈ W

theorem cut_of_orbit (cont : ∀ x, Continuous (fun g => ρ g x)) (f : D → Γ)
    (idx : (Subgroup.closure (Set.range f)).FiniteIndex) (bad : ¬ Strong (ρ ∘ f)) :
    HasCut ρ := by
  let H := Subgroup.closure (Set.range f)
  letI : H.FiniteIndex := idx
  obtain ⟨W,nz,proper,fin⟩ := finite_orbit (fun i => action_inj ρ (f i)) bad
  letI : MulAction H (Submodule ℝ V) := moveAction (ρ.comp H.subtype)
  have finite : (MulAction.orbit H W).Finite := fin.subset (by
    rintro _ ⟨g,rfl⟩
    exact orbit_closed ρ f fin g.val g.property)
  let K := MulAction.stabilizer H W
  haveI : K.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,MulAction.index_stabilizer]
    exact ((Set.ncard_pos finite).mpr (MulAction.nonempty_orbit W)).ne'
  let B := K.map H.subtype
  haveI : B.FiniteIndex := index_lift H K
  refine ⟨B.topologicalClosure,W,Subgroup.finiteIndex_of_le B.le_topologicalClosure,
    B.isClosed_topologicalClosure,nz,proper,?_⟩
  intro g hg x hx
  have incl : (B : Set Γ) ⊆ (fun g => ρ g x) ⁻¹' (W : Set V) := by
    rintro _ ⟨y,hy,rfl⟩
    have e : move ρ y.val W = W := MulAction.mem_stabilizer_iff.mp hy
    change ρ y.val x ∈ W
    exact e ▸ (show ρ y.val x ∈ move ρ y.val W from ⟨x,hx,rfl⟩)
  exact closure_minimal incl (W.closed_of_finiteDimensional.preimage (cont x)) hg

end FlagRecovery.Barrier.Passage.Sharp
end
