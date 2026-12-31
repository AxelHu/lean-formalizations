module
public import CommutingLifts.LieVerticesGreenCoefficient

/-!
# A split action on a transitive family and its signed regular coordinates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Actual
namespace Green

variable {G I D V K : Type} [Group G] [Group D] [Field K] [AddCommGroup V] [Module K V]

structure Chart (G I D : Type) [Group G] [Group D] where
  e : G ≃ I × D
  pr : G →* D
  inc : D →* G
  perm : G →* Perm I
  at_pr : ∀ w, (e w).2 = pr w
  left : ∀ g w, (e (g*w)).1 = perm g (e w).1
  right : ∀ w d, e (w * inc d) = ((e w).1, (e w).2 * d)

namespace Chart
variable (c : Chart G I D) {ρ : Representation K D V} (χ : D →* K)


theorem back (i : I) (d : D) : c.pr (c.e.symm (i,d)) = d := by
  rw [← c.at_pr,c.e.apply_symm_apply]

theorem split (d : D) : c.pr (c.inc d) = d := by
  have h := congrArg Prod.snd (c.right 1 d)
  simpa only [one_mul,c.at_pr,map_one] using h

theorem back_move (g : G) (i : I) (d : D) :
    c.e.symm (c.perm g i,c.pr g*d) = g*c.e.symm (i,d) := by
  apply c.e.injective
  rw [c.e.apply_symm_apply]
  exact Prod.ext (by rw [c.left,c.e.apply_symm_apply]) (by rw [c.at_pr,map_mul,c.back])

def move (ρ : Representation K D V) (g : G) : End K (I → V) :=
  χ (c.pr g) • LinearMap.pi (fun i => (ρ (c.pr g)).comp
    (LinearMap.proj (c.perm g⁻¹ i)))

theorem move_apply (g : G) (x : I → V) (i : I) :
    c.move χ ρ g x i = χ (c.pr g) • ρ (c.pr g) (x (c.perm g⁻¹ i)) := rfl

variable [Fintype D] (b : Frame ρ)

def send : (I → V) →ₗ[K] (G → K) :=
  LinearMap.pi fun w => χ (c.pr w) • (b.f.comp ((ρ (c.pr w)⁻¹).comp
    (LinearMap.proj (c.e w).1)))

def read : (G → K) →ₗ[K] (I → V) :=
  LinearMap.pi fun i => b.j.comp (LinearMap.pi fun d => χ d •
    (LinearMap.proj (c.e.symm (i,d))))

theorem send_apply (x : I → V) (w : G) :
    c.send χ b x w = χ (c.pr w) * b.i (x (c.e w).1) (c.pr w) := rfl

theorem read_apply (f : G → K) (i : I) :
    c.read χ b f i = b.j (fun d => χ d * f (c.e.symm (i,d))) := rfl

end Chart
end Green

end LieVertices

end
end CommutingLifts
