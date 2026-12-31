module

public import CommutingLifts.LieVerticesAffineRegularElementary
public import CommutingLifts.LieVerticesAffineRegularTransport
public import CommutingLifts.LieVerticesActionFactors

/-!
# The subgroup building with its original cochain action
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual Relative.Primal
open scoped TensorProduct Relative.Affine Flags.Symmetry Flags.Partition.Normal

namespace Elementary

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary G p)

def view :
    letI := h.abelian
    letI := h.vector
    Space (ZMod p) (Additive G) ≃o (Subgroup G)ᵒᵈ :=
  letI := h.abelian
  letI := h.vector
  (subspaces h).symm.dual

variable [Fintype G] (K : Type) [Field K]

theorem view_move (g : MulAut G) :
    letI := h.abelian
    letI := h.vector
    ∀ x : Space (ZMod p) (Additive G),
      View.tag (view h) ((relabel (gl h g)).e x) =
        Flags.Symmetry.relabel g (View.tag (view h) x) := by
  let := h.abelian
  let := h.vector
  intro x
  ext u
  change Additive.ofMul u ∈ ofDual ((relabel (gl h g)).e x) ↔
    u ∈ (View.tag (view h) x).map g.toMonoidHom
  rw [image_at,Subgroup.mem_map_equiv]
  rfl

/-- The ordinary factor in the subgroup cochain realization. -/
def change : Flags.Partition.Building K G ≃ₗ[K] Dual K (St h K) :=
  letI := h.abelian
  letI := h.vector
  View.cohomology (view h) K

theorem change_move (g : MulAut G) (v : Flags.Partition.Building K G) :
    change h K (Flags.Partition.Normal.upperAction K G g v) =
      (linear h K).dual g (change h K v) := by
  let := h.abelian
  let := h.vector
  apply LinearMap.ext
  intro u
  have ht (a) :
      u.val (a.map (relabel (gl h g)).e) = (linear h K g⁻¹ u).val a := by
    rw [linear_apply,map_inv,inv_inv]
  exact View.cohomology_move (view h) (relabel (gl h g)) g (view_move h g)
    (f := linear h K g⁻¹ u) (g := u) ht v

abbrev upper := (affine h K).tprod (Flags.Partition.Normal.upperAction K G)

/-- The affine factor is the unchanged lattice of the elementary abelian
group. The upper factor is exactly bounded subgroup flag cohomology. -/
def upperBasis : OrbitBasis (upper h K) :=
  (regular h K).tensor _ _ (LinearEquiv.refl K _) (change h K)
    (fun _ _ => rfl) (change_move h K)

theorem upper_move (g : MulAut G) (x : h.lattice K ⊗[K] Flags.Partition.Building K G) :
    (upperBasis h K).regular (upper h K g x) =
      Representation.leftRegular K (MulAut G) g ((upperBasis h K).regular x) :=
  (upperBasis h K).intertwine g x

theorem upper_orbit (g k : MulAut G) :
    upper h K g ((upperBasis h K).basis k) = (upperBasis h K).basis (g*k) :=
  (upperBasis h K).action g k

end Elementary

end
end CommutingLifts.LieVertices.AffineRegular
