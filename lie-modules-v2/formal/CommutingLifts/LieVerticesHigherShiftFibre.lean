module

public import CommutingLifts.LieVerticesHigherTrivial

/-!
# An acyclic middle term gives an explicit one-degree shift
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def fibreShift {X Y : Window R} (f : Arrow X Y)
    (h : ∀ x, X.d x = 0 → ∃ t, X.u t = x)
    (k : ∀ t, X.u t = 0 → ∃ b, Y.u b = f.l t) :
    Y.H ≃ₗ[R] f.fibre.H := by
  refine Y.byMap f.fibre ((0 : Y.mid →ₗ[R] X.mid).prod LinearMap.id) ?_ ?_ ?_
  · intro y hy
    exact (f.fibre_cycles 0 y).mpr ⟨map_zero _,(map_zero _).trans hy.symm⟩
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,he⟩ := (f.fibre_cycles x y).mp hxy
    obtain ⟨t,rfl⟩ := h x hx
    refine ⟨y - f.l t,(t,0),?_,?_⟩
    · rw [map_sub,← he,f.comm,sub_self]
    refine Prod.ext (zero_add _) ?_
    change y - f.l t + (f.l t - Y.u 0) = y
    rw [map_zero,sub_zero,sub_add_cancel]
  intro y _
  constructor
  · rintro ⟨⟨t,a⟩,he⟩
    have ht : X.u t = 0 := congrArg Prod.fst he
    have hy : f.l t - Y.u a = y := congrArg Prod.snd he
    obtain ⟨b,hb⟩ := k t ht
    exact ⟨b-a,by rw [map_sub,hb,hy]⟩
  rintro ⟨a,rfl⟩
  exact ⟨(0,-a),Prod.ext (map_zero X.u) (by
    change f.l 0 - Y.u (-a) = Y.u a
    rw [map_zero,map_neg,zero_sub,neg_neg])⟩

namespace Model

variable (C : Model R G) (σ : Rep R G M) (ρ : Rep R G A)
    (f : M →ₗ[R] A) (hf : Equivariant σ ρ f)

def arrow (hf : Equivariant σ ρ f) (n : ℕ) :
    Arrow (C.window σ (n+1)) (C.window ρ n) where
  l := post f
  m := post f
  comm x := (C.natural _ _ _ hf _ x).symm

variable (ha : C.acyclic σ)
    (hz : ∀ x, Fixed σ x → f x = 0)

include hf ha hz in
theorem earlier (n : ℕ) (x : C.idx (n+1) → M) (hx : C.d σ (n+1) x = 0) :
    ∃ t, C.d ρ n t = post f x := by
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero]
    exact funext fun i => (hz _ ((C.unique i).symm ▸ (C.start σ x).mp hx)).symm
  | succ n =>
    obtain ⟨t,rfl⟩ := ha n x hx
    exact ⟨post f t,C.natural _ _ _ hf _ t⟩

variable {K : Type} [AddCommGroup K] [Module R K]

def shiftIso (hs : Function.Surjective f) (κ : Rep R G K) (i : K →ₗ[R] M)
    (hi : Function.Injective i) (hm : Equivariant κ σ i)
    (he : ∀ x, f x = 0 ↔ ∃ z, i z = x) (n : ℕ) :
    C.H κ (n+1) ≃ₗ[R] C.H ρ n := by
  let a := C.arrow σ ρ f hf n
  have hl (x : (C.window ρ n).left) :
      ∃ t, (C.window σ (n+1)).u t = 0 ∧ a.l t = (C.window ρ n).u x := by
    obtain ⟨t,rfl⟩ := post_onto (J := C.idx n) hs x
    exact ⟨C.d σ n t,C.square σ n t,(C.natural σ ρ f hf n t).symm⟩
  exact (C.kernelIso n a hi hm he (fun _ => Iff.rfl) (fun _ => Iff.rfl)).trans
    ((a.kernelIso (post_onto (J := C.idx (n+1)) hs) hl).trans
      (fibreShift a (ha n) (C.earlier σ ρ f hf ha hz n)).symm)

end Model

end
end CommutingLifts.LieVertices.Higher
