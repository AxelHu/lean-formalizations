import SharpOrbit

/-!
## Restriction and quotient representations

The extension need not have an invariant complement. The representation
laws on the two diagonal spaces follow from the two intertwining maps.
-/

noncomputable section
open Module Topology
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Γ D V X Y : Type*} [Group Γ] [TopologicalSpace Γ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ρ : Γ →* (V →L[ℝ] V)} {R : Γ → X →L[ℝ] X} {Q : Γ → Y →L[ℝ] Y}

def leftRep (e : Extension ρ R Q) : Γ →* (X →L[ℝ] X) where
  toFun := R
  map_one' := by
    ext x
    have h := e.on_left 1 x
    rw [map_one,ContinuousLinearMap.one_apply] at h
    simpa only [e.left_id,ContinuousLinearMap.one_apply] using congrArg e.fst h.symm
  map_mul' g h := by
    ext x
    have eq := e.on_left (g*h) x
    rw [map_mul,ContinuousLinearMap.mul_apply,e.on_left,e.on_left] at eq
    simpa only [e.left_id,ContinuousLinearMap.mul_apply] using congrArg e.fst eq.symm

def rightRep (e : Extension ρ R Q) : Γ →* (Y →L[ℝ] Y) where
  toFun := Q
  map_one' := by
    ext y
    have h := e.on_right 1 (e.right y)
    rw [map_one,ContinuousLinearMap.one_apply,e.right_id] at h
    exact h.symm
  map_mul' g h := by
    ext y
    have eq := e.on_right (g*h) (e.right y)
    rw [map_mul,ContinuousLinearMap.mul_apply,e.on_right,e.on_right,e.right_id] at eq
    exact eq.symm

theorem continuous_left (e : Extension ρ R Q) (cont : ∀ x, Continuous (fun g => ρ g x))
    (x : X) : Continuous (fun g => leftRep e g x) := by
  have eq (g : Γ) : e.fst (ρ g (e.left x)) = leftRep e g x := by
    rw [e.on_left,e.left_id]; rfl
  exact (e.fst.continuous.comp (cont (e.left x))).congr eq

theorem continuous_right (e : Extension ρ R Q) (cont : ∀ x, Continuous (fun g => ρ g x))
    (y : Y) : Continuous (fun g => rightRep e g y) := by
  have eq (g : Γ) : e.snd (ρ g (e.right y)) = rightRep e g y := by
    rw [e.on_right,e.right_id]; rfl
  exact (e.snd.continuous.comp (cont (e.right y))).congr eq

omit [TopologicalSpace Γ] in
theorem lift_index (H : Subgroup Γ) (f : D → H)
    (idx : (Subgroup.closure (Set.range (fun i => (f i).val))).FiniteIndex) :
    (Subgroup.closure (Set.range f)).FiniteIndex := by
  let K := Subgroup.closure (Set.range f)
  have incl : Subgroup.closure (Set.range (fun i => (f i).val)) ≤ K.map H.subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨f i,Subgroup.subset_closure (Set.mem_range_self i),rfl⟩
  have ne := Subgroup.finiteIndex_iff.mp (Subgroup.finiteIndex_of_le incl)
  rw [Subgroup.index_map_subtype] at ne
  exact Subgroup.finiteIndex_iff.mpr fun eq => ne (by rw [show K.index = 0 from eq,zero_mul])

theorem closed_map (H : Subgroup Γ) (closed : IsClosed (H : Set Γ)) (K : Subgroup H)
    (ck : IsClosed (K : Set H)) : IsClosed ((K.map H.subtype : Subgroup Γ) : Set Γ) :=
  closed.isClosedMap_subtype_val _ ck

omit [TopologicalSpace Γ] in
theorem mem_map {H : Subgroup Γ} {K : Subgroup H} {x : H}
    (h : x.val ∈ K.map H.subtype) : x ∈ K := by
  obtain ⟨y,hy,eq⟩ := h
  exact H.subtype_injective eq ▸ hy

end FlagRecovery.Barrier.Passage.Sharp
end
