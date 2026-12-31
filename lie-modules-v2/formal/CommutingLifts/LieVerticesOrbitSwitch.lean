module
public import CommutingLifts.LieVerticesOrbitTest

/-!
# One column choice for each entire orbit of a p-group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module

namespace Packet

variable {G X I V K : Type} [Group G] [Field K]

open MulAction

variable [MulAction G X]

def travel (K G X : Type) [Field K] [Group G] [MulAction G X] :
    Representation K G (X → K) where
  toFun g := {
    toFun := fun x i => x (g⁻¹ • i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext x i; change x ((1 : G)⁻¹ • i) = x i; simp
  map_mul' g h := by
    ext x i
    change x ((g*h)⁻¹ • i) = x (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev,mul_smul]

abbrev Orb (G X : Type) [Group G] [MulAction G X] := Quotient (orbitRel G X)

def label (G : Type) [Group G] [MulAction G X] (i : X) : Orb G X := Quotient.mk _ i

theorem unchanged (g : G) (i : X) : label G (g • i) = label G i :=
  Quotient.sound (show g • i ∈ orbit G i from ⟨g,rfl⟩)

def pull (G : Type) [Group G] [MulAction G X] : (Orb G X → K) →ₗ[K] (X → K) :=
  LinearMap.funLeft K K (label G)

def sample (G X : Type) [Group G] [MulAction G X] : (X → K) →ₗ[K] (Orb G X → K) :=
  LinearMap.funLeft K K Quotient.out

theorem sample_pull (v : Orb G X → K) : sample G X (pull G v) = v := by
  ext j
  exact congrArg v j.out_eq

theorem pull_all (x : X → K) (h : ∀ g, travel K G X g x = x) :
    pull G (sample G X x) = x := by
  ext i
  have hm : (label G i).out ∈ orbit G i := Quotient.exact (label G i).out_eq
  obtain ⟨g,hg⟩ := hm
  change x (label G i).out = x i
  rw [← hg]
  have e : x (g⁻¹⁻¹ • i) = x i := congrFun (h g⁻¹) i
  rwa [inv_inv] at e

theorem carry_mask (c : Orb G X → Bool) (g : G) (x : X → K) :
    mask (c ∘ label G) (travel K G X g x) = travel K G X g (mask (c ∘ label G) x) := by
  ext i
  change (if c (label G i) then x (g⁻¹ • i) else 0) =
    (if c (label G (g⁻¹ • i)) then x (g⁻¹ • i) else 0)
  rw [unchanged]

theorem carry_switch (T : End K (X → K))
    (h : ∀ g x, T (travel K G X g x) = travel K G X g (T x))
    (c : Orb G X → Bool) (g : G) (x : X → K) :
    switch T (c ∘ label G) (travel K G X g x) =
      travel K G X g (switch T (c ∘ label G) x) := by
  rw [switch_apply,switch_apply,carry_mask,h,← map_sub,h,map_add]
  simp only [map_sub]

variable [Fintype G] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem orbit_choice (hp : IsPGroup p G) (T : End K (X → K))
    (h : ∀ g x, T (travel K G X g x) = travel K G X g (T x)) :
    ∃ c : X → Bool, (∀ (g : G) i, c (g • i) = c i) ∧ Function.Bijective (switch T c) := by
  let H := (sample G X).comp (T.comp (pull G))
  obtain ⟨c,hc⟩ := choice H
  refine ⟨c ∘ label G,fun g i => congrArg c (unchanged g i),?_⟩
  suffices H : Function.Injective (switch T (c ∘ label G)) from
    ⟨H,LinearMap.injective_iff_surjective.mp H⟩
  apply detects hp _ _ (carry_switch T h c)
  intro x hx ht
  let v := sample G X x
  have eq : pull G v = x := pull_all x ht
  have test : sample G X (switch T (c ∘ label G) (pull G v)) = switch H c v := by
    have he : mask (c ∘ label G) (pull G v) = pull G (mask c v) := rfl
    rw [switch_apply,switch_apply,he,← map_sub,map_add,map_sub,sample_pull]
    rfl
  rw [eq,hx,map_zero] at test
  have hv : v = 0 := hc (test.symm.trans (map_zero _).symm)
  rw [← eq,hv,map_zero]
end Packet

end LieVertices

end
end CommutingLifts
