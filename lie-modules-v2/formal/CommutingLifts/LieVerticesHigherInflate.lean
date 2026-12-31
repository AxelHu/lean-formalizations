module

public import CommutingLifts.LieVerticesHigherEliminate

/-!
# One inflation map for all complements
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tensor

variable (C : Model R G)

variable {ρ : Rep R G A} {σ : Rep R G M} {V : Vertical ρ}

/-- This identification concerns a single vertical differential on coefficients. -/
structure Constants (V : Vertical ρ) (σ : Rep R G M) where
  f : M →ₗ[R] A
  inj : Function.Injective f
  move : Equivariant σ ρ f
  closed : ∀ x, V.v false (f x) = 0
  lift : ∀ y, V.v false y = 0 → ∃ x, f x = y

variable (K : Constants V σ)

def inflate (n : ℕ) : Row C (n+1) M →ₗ[R] Tot C (n+1) A := head.comp (post K.f)

theorem inflate_inj (n : ℕ) : Function.Injective (inflate C K n) := by
  intro x y h
  exact post_injective K.inj (congrArg front h)

theorem inflate_d (n : ℕ) (x : Row C (n+1) M) :
    diff C V (n+1) false (inflate C K n x) =
      inflate C K (n+1) (C.d σ (n+1) x) := by
  change diff C V (n+1) false (head (post K.f x)) = head (post K.f _)
  rw [d_head_fixed _ _ _ (x := post K.f x) (funext fun i => K.closed (x i)),
    C.natural _ _ _ K.move]

theorem inflate_closed (n : ℕ) (x : Row C (n+1) M) :
    diff C V (n+1) false (inflate C K n x) = 0 ↔ C.d σ (n+1) x = 0 := by
  rw [inflate_d]
  exact ⟨fun h => inflate_inj C K (n+1) (h.trans (map_zero _).symm),
    fun h => by rw [h,map_zero]⟩

theorem inflate_reduce (hv : ExactColumns V) (n : ℕ) (x : Tot C (n+1) A)
    (hx : back (diff C V (n+1) false x) = 0) :
    ∃ y t, inflate C K n y + diff C V n false t = x := by
  obtain ⟨z,t,hz,ht⟩ := eliminate C V hv n false x hx
  choose y hy using fun i => K.lift (z i) (congrFun hz i)
  refine ⟨y,t,?_⟩
  change head (post K.f y) + _ = _
  rw [show post K.f y = z from funext hy,ht]

theorem inflate_onto (hv : ExactColumns V) (n : ℕ) {x : Tot C (n+1) A}
    (hx : diff C V (n+1) false x = 0) :
    ∃ y t, C.d σ (n+1) y = 0 ∧ inflate C K n y + diff C V n false t = x := by
  obtain ⟨y,t,ht⟩ := inflate_reduce C K hv n x (by rw [hx,map_zero])
  refine ⟨y,t,(inflate_closed C K n y).mp ?_,ht⟩
  rw [← ht,map_add,square,add_zero] at hx
  exact hx

include K in
theorem inflate_reflect (hv : ExactColumns V) (n : ℕ) {x : Row C (n+2) M}
    {y : Tot C (n+1) A} (he : diff C V (n+1) false y = inflate C K (n+1) x) :
    ∃ z, C.d σ (n+1) z = x := by
  obtain ⟨z,t,ht⟩ := inflate_reduce C K hv n y (by rw [he]; rfl)
  refine ⟨z,inflate_inj C K (n+1) ?_⟩
  rw [← ht,map_add,square,add_zero,inflate_d] at he
  exact he

include K in
theorem inflate_acyclic (hv : ExactColumns V) (ha : C.acyclic σ)
    (n : ℕ) (x : Tot C (n+2) A) (hx : diff C V (n+2) false x = 0) :
    ∃ y, diff C V (n+1) false y = x := by
  obtain ⟨y,t,hy,ht⟩ := inflate_onto C K hv (n+1) hx
  obtain ⟨z,rfl⟩ := ha n y hy
  exact ⟨inflate C K n z + t,by rw [map_add,inflate_d,ht]⟩

end Tensor

end
end CommutingLifts.LieVertices.Higher
