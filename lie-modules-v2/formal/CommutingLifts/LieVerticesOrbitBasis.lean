module
public import CommutingLifts.LieVerticesOrbitSwitch

/-!
# A permutation summand is based by the images of a union of basis orbits
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix

namespace Packet

variable {G X I V K : Type} [Group G] [Field K]

open MulAction

variable [MulAction G X]

variable [Fintype G] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]
    [AddCommGroup V] [Module K V]

/-- One may take actual columns of the original surjection, with
no change of basis inside a retained orbit. -/
theorem columns (hp : IsPGroup p G) (q : (X → K) →ₗ[K] V) (s : V →ₗ[K] (X → K))
    (split : ∀ v, q (s v) = v)
    (h : ∀ g x, s (q (travel K G X g x)) = travel K G X g (s (q x))) :
    ∃ c : X → Bool, (∀ (g : G) i, c (g • i) = c i) ∧
      ∃ b : Basis {i // c i} K V, ∀ i, b i = q (Pi.single i.val 1) := by
  obtain ⟨c,hc,hb⟩ := orbit_choice hp (s.comp q) h
  let U := LinearEquiv.ofBijective _ hb
  let B := (Pi.basisFun K X).map U
  let Y := {i // c i}
  let val : Y → X := Subtype.val
  let u : Y → V := fun i => q (Pi.single i.val 1)
  have table (i : X) : B i = if c i then s (q (Pi.single i 1))
      else Pi.single i 1 - s (q (Pi.single i 1)) := by
    rw [show B i = U (Pi.basisFun K X i) from Basis.map_apply ..,Pi.basisFun_apply]
    exact switched (s.comp q) c i
  have linear : LinearIndependent K u := by
    apply LinearIndependent.of_comp s
    have eq : s ∘ u = B ∘ val := by
      ext i
      rw [Function.comp_apply,Function.comp_apply,table,ite_eq_left i.property]
    rw [eq]
    exact B.linearIndependent.comp _ Subtype.val_injective
  have spanning : ⊤ ≤ Submodule.span K (Set.range u) := by
    have key : ⊤ ≤ (Submodule.span K (Set.range u)).comap q := by
      rw [← B.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      change q (B i) ∈ Submodule.span K (Set.range u)
      rw [table]
      by_cases hi : c i
      · rw [ite_eq_left hi,split]
        exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      · rw [ite_eq_right hi,map_sub,split,sub_self]
        exact Submodule.zero_mem _
    intro v _
    have ht : q (s v) ∈ Submodule.span K (Set.range u) := key (Submodule.mem_top (x := s v))
    rwa [split] at ht
  exact ⟨c,hc,Basis.mk linear spanning,fun i => Basis.mk_apply ..⟩

omit [Fintype G] [Fintype X] in
theorem permute_atom (g : G) (i : X) :
    travel K G X g (Pi.single i 1) = Pi.single (g • i) 1 := by
  ext j
  change (Pi.single i 1 : X → K) (g⁻¹ • j) = _
  simp [Pi.single_apply,inv_smul_eq_iff]

theorem permuted (hp : IsPGroup p G) (q : (X → K) →ₗ[K] V) (s : V →ₗ[K] (X → K))
    (split : ∀ v, q (s v) = v) (ρ : G → V → V)
    (hq : ∀ g x, q (travel K G X g x) = ρ g (q x))
    (hs : ∀ g v, s (ρ g v) = travel K G X g (s v)) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I K V), ∀ g i, ∃ j, ρ g (b i) = b j := by
  obtain ⟨c,hc,b,hb⟩ := columns hp q s split (fun g x => by rw [hq,hs])
  refine ⟨_,inferInstance,b,fun g i => ⟨⟨g • i.val,(hc g i.val).trans i.property⟩,?_⟩⟩
  rw [hb,hb,← hq,permute_atom]
end Packet

end LieVertices

end
end CommutingLifts
