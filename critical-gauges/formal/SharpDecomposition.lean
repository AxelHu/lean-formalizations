import SharpRepresentations

/-!
## Simultaneously obtaining strongly irreducible diagonal blocks

First work over an arbitrary topological group. At a proper cut we
restrict the representation to the smaller finite-index group and
recurse on the two dimensions. The conclusion remains valid after
every further finite-index restriction. This permits a single common
normal subgroup for all coordinates.
-/

noncomputable section
open Module Topology
namespace FlagRecovery.Barrier.Passage.Sharp

universe u v w

inductive SimpleFlag {D : Type*} :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
      [FiniteDimensional ℝ V], (D → V →L[ℝ] V) → Prop where
  | tip {V : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      {T : D → V →L[ℝ] V} (strong : Strong T) : SimpleFlag T
  | split {V X Y : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] [FiniteDimensional ℝ Y]
      {T : D → V →L[ℝ] V} {R : D → X →L[ℝ] X} {Q : D → Y →L[ℝ] Y}
      (e : Extension T R Q) (l : SimpleFlag R) (q : SimpleFlag Q) : SimpleFlag T

theorem flag_dimension (n : ℕ) :
    ∀ {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
      [FiniteDimensional ℝ V] (ρ : Γ →* (V →L[ℝ] V)),
      (∀ x, Continuous (fun g => ρ g x)) → finrank ℝ V ≤ n →
      ∃ H : Subgroup Γ, H.FiniteIndex ∧ IsClosed (H : Set Γ) ∧
        ∀ (D : Type w) (f : D → Γ), (∀ i, f i ∈ H) →
          (Subgroup.closure (Set.range f)).FiniteIndex → SimpleFlag (ρ ∘ f) := by
  induction n with
  | zero =>
    intro Γ _ _ _ V _ _ _ _ ρ cont dim
    exact False.elim ((finrank_pos (R := ℝ) (M := V)).not_ge dim)
  | succ n ih =>
    intro Γ _ _ _ V _ _ _ _ ρ cont dim
    by_cases cut : HasCut ρ
    · obtain ⟨H,U,idx,closed,nz,proper,inv⟩ := cut
      obtain ⟨W,compl⟩ := Submodule.exists_isCompl U
      obtain ⟨nu,nw,du,dw⟩ := split_dims nz proper compl
      let σ := ρ.comp H.subtype
      have cont' (x) : Continuous (fun h => σ h x) :=
        (cont x).comp continuous_subtype_val
      obtain ⟨R,Q,⟨e⟩⟩ := extension_of_subspace (T := σ)
        (fun i => inv _ i.property) compl
      obtain ⟨L,li,cl,left⟩ := ih (leftRep e) (continuous_left e cont') (by omega)
      obtain ⟨M,mi,cm,right⟩ := ih (rightRep e) (continuous_right e cont') (by omega)
      let K := L ⊓ M
      have ck : IsClosed (K : Set H) := cl.inter cm
      refine ⟨K.map H.subtype,index_lift H K,closed_map H closed K ck,?_⟩
      intro D f mem fi
      have inside (i) : f i ∈ H := by
        obtain ⟨y,_,hy⟩ := mem i
        exact hy ▸ y.property
      let g : D → H := fun i => ⟨f i,inside i⟩
      have both (i) : g i ∈ K := mem_map (x := g i) (mem i)
      have gen := lift_index H g fi
      exact SimpleFlag.split (e.reindex g)
        (left D g (fun i => (both i).1) gen) (right D g (fun i => (both i).2) gen)
    · refine ⟨⊤,inferInstance,isClosed_univ,?_⟩
      intro D f _ fi
      exact SimpleFlag.tip (Classical.byContradiction fun bad => cut (cut_of_orbit ρ cont f fi bad))

theorem common_group {J : Type*} [Finite J]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {V : J → Type u} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
    (ρ : ∀ j, Γ →* (V j →L[ℝ] V j)) (cont : ∀ j x, Continuous (fun g => ρ j g x)) :
    ∃ H : Subgroup Γ, H.FiniteIndex ∧ H.Normal ∧ IsClosed (H : Set Γ) ∧
      ∀ (D : Type w) (f : D → Γ), (∀ i, f i ∈ H) →
        (Subgroup.closure (Set.range f)).FiniteIndex → ∀ j, SimpleFlag (ρ j ∘ f) := by
  choose K idx cl flag using fun j => flag_dimension (finrank ℝ (V j)) (ρ j) (cont j) le_rfl
  let H := ⨅ j, K j
  haveI : H.FiniteIndex := Subgroup.finiteIndex_iInf idx
  have hcl : IsClosed (H : Set Γ) := by
    rw [show (H : Set Γ) = ⋂ j, (K j : Set Γ) by ext; simp [H]]
    exact isClosed_iInter cl
  refine ⟨H.normalCore,inferInstance,inferInstance,H.normalCore_isClosed hcl,?_⟩
  intro D f mem fi j
  apply flag j D f _ fi
  exact fun i => (iInf_le K j) (H.normalCore_le (mem i))

end FlagRecovery.Barrier.Passage.Sharp
end
