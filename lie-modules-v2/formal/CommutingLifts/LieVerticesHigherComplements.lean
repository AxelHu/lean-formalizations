module

public import CommutingLifts.LieVerticesHigherResolution

/-!
# The middle coefficient representation in the line recursion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

/-- The quotient map with kernel the graph of a complement. Elements of
the quotient are labelled using the inverse, so cochains use right shifts. -/
def label (φ : G →* B) : G × B →* B where
  toFun z := z.2 * (φ z.1)⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [Prod.snd_mul,Prod.fst_mul,map_mul,mul_inv_rev]; ac_rfl

theorem kernel (φ : G →* B) (x : G × B) : x ∈ (label φ).ker ↔ x.2 = φ x.1 :=
  mul_inv_eq_one

theorem split (φ : G →* B) (x : G × B) :
    x = (x.1,φ x.1) * (1,label φ x) := by
  ext <;> simp [label]

theorem transverse (φ : G →* B) (b : B) : label φ (1,b) = b := by simp [label]

abbrev Families (I B A : Type) := Option I → B → A
abbrev Copies (I A : Type) := Option I → A

def middle : Rep R (G × B) (Families I B A) where
  toFun g := {
    toFun := fun u i b => ρ g.1 (u i (b * label (χ i) g))
    map_add' := by intro u v; funext i b; simp
    map_smul' := by intro r u; funext i b; simp }
  map_one' := by apply LinearMap.ext; intro u; funext i b; simp
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    funext i b
    change ρ (g.1 * h.1) (u i (b * label (χ i) (g*h))) =
      ρ g.1 (ρ h.1 (u i (b * label (χ i) g * label (χ i) h)))
    rw [map_mul,mul_apply_eq_comp,map_mul,mul_assoc]

def inflated (B : Type) [Group B] : Rep R (G × B) A := ρ.comp (MonoidHom.fst G B)

def copies (I : Type) : Rep R G (Copies I A) where
  toFun g := post (ρ g)
  map_one' := by apply LinearMap.ext; intro u; funext i; simp
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    funext i
    change ρ (g*h) (u i) = ρ g (ρ h (u i))
    rw [map_mul,mul_apply_eq_comp]

theorem middle_step (g : G × B) (x : Families I B A) (i : Option I) (b : B) :
    middle χ ρ g x i b = ρ g.1 (x i (b * label (χ i) g)) := rfl

theorem middle_translate (a : B) (x : Families I B A) (i : Option I) (b : B) :
    vertical (middle χ ρ) a x i b = x i (b*a) := by
  change ρ 1 (x i (b * label (χ i) (1,a))) = _
  rw [transverse,map_one,one_apply_eq_self]

end Line

end
end CommutingLifts.LieVertices.Higher
