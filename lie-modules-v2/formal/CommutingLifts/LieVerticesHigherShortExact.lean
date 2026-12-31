module

public import CommutingLifts.LieVerticesHigherDyadic

/-!
# Dimension shifting with an arbitrary acyclic middle coefficient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {K : Type} [AddCommGroup K] [Module R K]

/-- The maps are maps of modules. Acyclicity only concerns the middle
term and is verified by the chosen coinduced module in the applications. -/
structure AcyclicSequence (C : Model R G) (κ : Rep R G K) (σ : Rep R G M)
    (ρ : Rep R G A) where
  i : K →ₗ[R] M
  f : M →ₗ[R] A
  hi : Equivariant κ σ i
  hf : Equivariant σ ρ f
  injective : Function.Injective i
  surjective : Function.Surjective f
  exact : ∀ y, f y = 0 ↔ ∃ z, i z = y
  acyclic : C.acyclic σ

namespace AcyclicSequence

variable {C : Model R G} {κ : Rep R G K} {σ : Rep R G M} {ρ : Rep R G A}
    (q : AcyclicSequence C κ σ ρ)

abbrev arrow (n : ℕ) := C.arrow σ ρ q.f q.hf n

def fibreIso (n : ℕ) : C.H κ (n+1) ≃ₗ[R] (q.arrow n).fibre.H := by
  have hl (x : (C.window ρ n).left) :
      ∃ t, (C.window σ (n+1)).u t = 0 ∧ (q.arrow n).l t = (C.window ρ n).u x := by
    obtain ⟨t,rfl⟩ := post_onto (J := C.idx n) q.surjective x
    exact ⟨C.d σ n t,C.square σ n t,(C.natural σ ρ q.f q.hf n t).symm⟩
  exact (C.kernelIso n (q.arrow n) q.injective q.hi q.exact
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)).trans
    ((q.arrow n).kernelIso (post_onto (J := C.idx (n+1)) q.surjective) hl)

def later (n : ℕ) : C.H κ (n+2) ≃ₗ[R] C.H ρ (n+1) := by
  have earlier (x : C.idx (n+2) → M) (hx : C.d σ (n+2) x = 0) :
      ∃ t, C.d ρ (n+1) t = post q.f x := by
    obtain ⟨t,rfl⟩ := q.acyclic n x hx
    exact ⟨post q.f t,C.natural _ _ _ q.hf _ t⟩
  exact (q.fibreIso (n+1)).trans
    (fibreShift (q.arrow (n+1)) (q.acyclic (n+1)) earlier).symm

abbrev first : Window R :=
  ⟨box R (fixedSub σ),box R A,box R (G → A),q.f.comp (fixedSub σ).subtype,test ρ,
    fun x => (test_zero _ _).mpr fun g =>
      (q.hf g x.val).symm.trans (congrArg q.f ((fixed_mem _ _).mp x.property g))⟩

end AcyclicSequence

end
end CommutingLifts.LieVertices.Higher
