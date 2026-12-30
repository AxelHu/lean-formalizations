module
public import CommutingLifts.LieVerticesDeflation

/-!
# Translation on affine cycles and its modular invariants
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace AffineCycles

/- The group of translations is written multiplicatively. A chain is
indexed by a point and a direction flag. The map δ encodes the faces
which delete a direction, and B i is the first line of flag i. -/

variable {G I J R : Type} [Group G] [Fintype G] [CommRing R]
    (B : I → Subgroup G) (δ : (I → R) →ₗ[R] (J → R))

def cycles : Submodule R (G → I → R) where
  carrier := {f | (∀ x, δ (f x) = 0) ∧ ∀ x i, ∑ h : B i, f (x*h.val) i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      simp [hf.1 x, hg.1 x]
    · intro x i
      simp [sum_add_distrib, hf.2 x i, hg.2 x i]
  smul_mem' := by
    intro r f hf
    constructor
    · intro x
      simp [hf.1 x]
    · intro x i
      simp [← mul_sum, hf.2 x i]

def act : Representation R G (cycles B δ) where
  toFun g := {
    toFun := fun f => ⟨fun x => f.val (g⁻¹*x), by
      constructor
      · intro x
        exact f.property.1 _
      · intro x i
        simp only [← mul_assoc]
        exact f.property.2 _ _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x i
    change f.val (1⁻¹ * x) i = f.val x i
    simp
  map_mul' g h := by
    ext f x i
    change f.val ((g*h)⁻¹*x) i = f.val (h⁻¹*(g⁻¹*x)) i
    rw [mul_inv_rev, mul_assoc]

def coord (x : G) (i : I) : cycles B δ →ₗ[R] R where
  toFun f := f.val x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem total_zero (f : cycles B δ) (i : I) :
    ∑ x : G, f.val x i = 0 := by
  rw [Norms.sum_cosets (B i) (fun x => f.val x i)]
  exact sum_eq_zero (fun q _ => f.property.2 _ i)

theorem norm_zero : (act B δ).norm = 0 := by
  ext f x i
  change coord B δ x i ((act B δ).norm f) = 0
  rw [Norms.norm_apply, map_sum]
  refine Eq.trans ?_ (total_zero B δ f i)
  apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x))
  intro g
  rfl

/-- Invariants are constant in the point coordinate. -/
theorem constant {f : cycles B δ} (h : f ∈ Norms.fixed (act B δ)) (x : G) :
    f.val x = f.val 1 := by
  have he : f.val ((x⁻¹)⁻¹ * 1) = f.val 1 := congrArg (fun y => y.val 1) (h x⁻¹)
  simpa using he

variable {p : ℕ}

theorem killed (hB : ∀ i, Fintype.card (B i) = p)
    {f : cycles B δ} (h : f ∈ Norms.fixed (act B δ)) (i : I) :
    (p : R) * f.val 1 i = 0 := by
  have h0 := f.property.2 1 i
  simpa [constant B δ h, hB, nsmul_eq_mul] using h0

theorem no_fixed (hB : ∀ i, Fintype.card (B i) = p)
    (hp : IsSMulRegular R (p : R)) :
    Norms.fixed (act B δ) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  ext x i
  change f.val x i = 0
  rw [constant B δ hf]
  apply hp
  exact (killed B δ hB hf i).trans (mul_zero _).symm

/-- In characteristic p, the point equations disappear on invariants.
The direction equations remain, giving the linear building cycles. -/
def modular (hB : ∀ i, Fintype.card (B i) = p) (hp : (p : R) = 0) :
    Norms.fixed (act B δ) ≃ₗ[R] LinearMap.ker δ where
  toFun f := ⟨f.val.val 1, f.val.property.1 1⟩
  invFun v := ⟨⟨fun _ => v.val, by
    constructor
    · exact fun _ => v.property
    · intro x i
      simp [hB, nsmul_eq_mul, hp]⟩, fun _ => rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (constant B δ f.property x).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AffineCycles

end LieVertices

end
end CommutingLifts
