module
public import CommutingLifts.LieVerticesKernelTest
public import CommutingLifts.LieVerticesOrbitKernel

/-!
# A regular basis from one injective orbit norm and an upper dimension bound
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Regular
variable {G Z Y K : Type} [Group G] [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]


def translate (K : Type) [Field K] (G : Type) [Group G]
    (Z : Type) [AddCommGroup Z] [Module K Z] : Representation K G (G → Z) where
  toFun g := {
    toFun f h := f (g⁻¹*h)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext h
    exact congrArg f (by rw [inv_one,one_mul] : (1 : G)⁻¹*h = h)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext u
    exact congrArg f (by rw [mul_inv_rev,mul_assoc] : (g*h)⁻¹*u = h⁻¹*(g⁻¹*u))

variable [Fintype G] (ρ : Representation K G Y) (i : Z →ₗ[K] Y)

def total : Z →ₗ[K] Y := ∑ g : G, (ρ g).comp i

theorem total_apply (x : Z) : total ρ i x = ∑ g : G, ρ g (i x) := by
  rw [total,LinearMap.sum_apply]
  rfl

def expansion : (G → Z) →ₗ[K] Y := ∑ g : G,
  (ρ g).comp (i.comp (LinearMap.proj g))

theorem expansion_apply (f : G → Z) :
    expansion ρ i f = ∑ g : G, ρ g (i (f g)) := by
  rw [expansion,LinearMap.sum_apply]
  rfl

theorem intertwine (g : G) (f : G → Z) :
    expansion ρ i (translate K G Z g f) = ρ g (expansion ρ i f) := by
  rw [expansion_apply,expansion_apply,map_sum,
    ← Equiv.sum_comp (Equiv.mulLeft g) (fun a => ρ a (i (translate K G Z g f a)))]
  apply sum_congr rfl
  intro b _
  change ρ (g*b) (i (f (g⁻¹*(g*b)))) = _
  rw [inv_mul_cancel_left,map_mul]
  rfl

theorem expansion_const (x : Z) :
    expansion ρ i (fun _ => x) = total ρ i x := by rw [expansion_apply,total_apply]

omit [Fintype G] in
theorem unique_const (f : G → Z) (h : ∀ g, translate K G Z g f = f) :
    (fun _ : G => f 1) = f := by
  funext g
  have e := congrFun (h g) g
  change f (g⁻¹*g) = f g at e
  rwa [inv_mul_cancel] at e

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem expansion_injective (hp : IsPGroup p G) (h : Function.Injective (total ρ i)) :
    Function.Injective (expansion ρ i) := by
  apply detect hp (translate K G Z) ρ _ (intertwine ρ i)
  intro f hz hi
  have eq := unique_const (K := K) f hi
  rw [← eq,expansion_const] at hz
  have h0 := h (hz.trans (map_zero _).symm)
  rw [← eq,h0]
  rfl

theorem expansion_bijective [FiniteDimensional K Z] [FiniteDimensional K Y]
    (hp : IsPGroup p G) (h : Function.Injective (total ρ i))
    (dim : finrank K Y ≤ Nat.card G * finrank K Z) :
    Function.Bijective (expansion ρ i) := by
  have hi := expansion_injective ρ i hp h
  refine ⟨hi,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj hi]
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
  rw [Module.finrank_pi_fintype]
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using dim

end Regular

end LieVertices

end
end CommutingLifts
