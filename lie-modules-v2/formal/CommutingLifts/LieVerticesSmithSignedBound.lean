module

public import CommutingLifts.LieVerticesSmithDoubleCover

/-!
# Twice the saturation lies in the signed image

The transfer from the unsigned double cover works without
decomposing the signed representation into transitive pieces.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Dynkin Signs

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

theorem pull_intertwines {s : Signs G X} {t : Signs G Y} (u : (X → ℤ) →ₗ[ℤ] (Y → ℤ))
    (hu : ∀ (g : G) v, u (s.step ℤ g v) = t.step ℤ g (u v)) (w : A ℤ G) (v : X → ℤ) :
    u (s.pull ℤ w v) = t.pull ℤ w (u v) := by
  induction w using MonoidAlgebra.induction_on with
  | of g => rw [pull_basis,pull_basis,hu]
  | add a b ha hb => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,ha]

theorem signed_bound [Fintype G] (s : Signs G X) {w : A ℤ G}
    (hs : Saturated (ideal w)) (h : Covered (action w)) : Bound 2 (s.pull ℤ w).range := by
  let := s.orientation
  let t := plain G (X × ℤˣ)
  have h₁ := pull_intertwines (s := s) (t := t) (embed X) s.embed_step w
  have h₂ := pull_intertwines (s := t) (t := s) (project X) s.project_step w
  intro v d hd hv
  obtain ⟨a,ha⟩ := hv
  have he : d • embed X v ∈ (t.pull ℤ w).range := by
    refine ⟨embed X a,?_⟩
    rw [← h₁,ha,map_smul]
  obtain ⟨y,hy⟩ := saturated_iff.mp (permutation_saturated (X × ℤˣ) hs h) _ _ hd he
  exact ⟨project X y,(h₂ y).symm.trans ((congrArg (project X) hy).trans (double _))⟩

theorem lie_signed {n : ℕ} [MulAction (Sn n) X] (s : Signs (Sn n) X)
    (hn : 1 ≤ n) (h : LocalPowers (lieRep ℤ n)) :
    Bound 2 (s.pull ℤ (element ℤ n)).range :=
  signed_bound s (lattice_saturated hn) (covers _ h)

end
end CommutingLifts.LieVertices.Smith
