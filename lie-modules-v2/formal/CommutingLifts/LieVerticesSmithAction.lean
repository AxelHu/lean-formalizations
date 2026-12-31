module

public import CommutingLifts.LieVerticesSmithLattice
public import CommutingLifts.LieVerticesDescent

/-!
# The left action on the integral image

The multiplication map defining the image is equivariant. Write
the hypothesis on local norms using the action on this actual
range, including its canonical inclusion in the regular module.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Dynkin Norms

variable {G R : Type} [Group G] [CommRing R]

def regular (R G : Type) [CommRing R] [Group G] : Representation R G (A R G) where
  toFun g := LinearMap.mulLeft R (of R G g)
  map_one' := by
    apply LinearMap.ext
    intro x
    simp only [map_one,LinearMap.mulLeft_apply,one_mul,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change of R G (g*h) * x = of R G g * (of R G h * x)
    rw [map_mul,mul_assoc]

theorem regular_apply (g : G) (x : A R G) :
    regular R G g x = of R G g * x := rfl

theorem regular_coeff (g : G) (x : A R G) (t : G) :
    (regular R G g x).coeff t = x.coeff (g⁻¹*t) := by
  rw [regular_apply,of_apply,coeff_single_mul_apply,one_mul]

theorem right_commutes (w : A R G) (g : G) (x : A R G) :
    right w (regular R G g x) = regular R G g (right w x) :=
  mul_assoc _ _ _

theorem stable (w : A R G) (g : G) {x : A R G} (hx : x ∈ ideal w) :
    regular R G g x ∈ ideal w := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,right_commutes w g y⟩

def action (w : A R G) : Representation R G (ideal w) where
  toFun g := (regular R G g).restrict (fun _ hx => stable w g hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_one (regular R G)) x.val)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_mul (regular R G) g h) x.val)

theorem action_val (w : A R G) (g : G) (x : ideal w) :
    (action w g x).val = regular R G g x.val := rfl

abbrev lieRep (R : Type) [CommRing R] (n : ℕ) := action (element R n)

def Covered {M : Type} [AddCommGroup M] [Module R M] [Fintype G]
    (ρ : Representation R G M) : Prop :=
  ∀ H : Subgroup G, fixed (sub ρ H) ≤ LinearMap.range (sub ρ H).norm

theorem covers_localized {M : Type} [AddCommGroup M] [Fintype G]
    (ρ : Representation ℤ G M) (h : ∀ H : Subgroup G, LocalAt ρ H) : Covered ρ :=
  fun H => integral_at ρ H (h H)

end
end CommutingLifts.LieVertices.Smith
