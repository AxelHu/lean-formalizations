module

public import CommutingLifts.LieVerticesMapInduceFamily

/-!
# Assembly of intertwiners on a finite sum of induced modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {P : I → Subgroup G} {B : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    (ρ : Representation R G A) (σ : ∀ i, Representation R (P i) (B i))

abbrev Space := ∀ i, induced (σ i)

abbrev blocks : Representation R G (Space σ) := family fun i => act (σ i)

/-- Restriction of a map to the identity coset of the indicated copy. -/
def piece (v : Space σ →ₗ[R] A) (i : I) : B i →ₗ[R] A :=
  (v.comp (incl R (fun j => induced (σ j)) i)).comp (seed (σ i))

theorem component_move (v : Space σ →ₗ[R] A) (hv : v ∈ MapLift.hom (blocks σ) ρ) (i : I) :
    v.comp (incl R (fun j => induced (σ j)) i) ∈ MapLift.hom (act (σ i)) ρ := by
  intro t x
  rw [LinearMap.comp_apply,incl_move (fun j => act (σ j)) i t x]
  exact hv t _

theorem piece_move (v : Space σ →ₗ[R] A) (hv : v ∈ MapLift.hom (blocks σ) ρ) (i : I) :
    piece σ v i ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) :=
  at_seed ρ (σ i) _ (component_move ρ σ v hv i)

variable [Fintype G] [Fintype I] (u : ∀ i, B i →ₗ[R] A)

def assemble : Space σ →ₗ[R] A :=
  ∑ i, (frob ρ (σ i) (u i)).comp (LinearMap.proj i)

theorem assemble_apply (x : Space σ) :
    assemble ρ σ u x = ∑ i, frob ρ (σ i) (u i) (x i) := by
  rw [assemble,LinearMap.sum_apply]
  rfl

theorem assemble_move (hu : ∀ i, u i ∈ MapLift.hom (σ i) (Norms.sub ρ (P i))) :
    assemble ρ σ u ∈ MapLift.hom (blocks σ) ρ := by
  intro t x
  rw [assemble_apply,assemble_apply,map_sum]
  exact sum_congr rfl fun i _ => frob_move ρ (σ i) (u i) (hu i) t _

theorem assemble_recover (v : Space σ →ₗ[R] A) (hv : v ∈ MapLift.hom (blocks σ) ρ) :
    assemble ρ σ (piece σ v) = v := by
  apply LinearMap.ext
  intro x
  have he := congrArg v (sum_incl (R := R) x)
  rw [map_sum] at he
  rw [assemble_apply]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  exact LinearMap.congr_fun (frob_recover ρ (σ i) _ (component_move ρ σ v hv i)) _

end
end CommutingLifts.LieVertices.MapInduce
