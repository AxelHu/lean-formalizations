module
public import CommutingLifts.LieVerticesRelativeDirectionNorm
public import CommutingLifts.LieVerticesNorms

/-!
# Pullback along groups of translations, including all automorphisms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


variable {J : Type} [Group J]

def reindex (s : Flags.Flat.Shift G V) (t : Flags.Flat.Shift J W)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) (e : G ≃* J) :
    V ≃ₗ[ZMod p] W := by
  let l := Equiv.ofBijective s.move hs
  let r := Equiv.ofBijective t.move ht
  let σ := (l.symm.trans e.toEquiv).trans r
  have he (g : G) : σ (s.move g) = t.move (e g) := by
    change t.move (e (l.symm (l g))) = _
    rw [l.symm_apply_apply]
  let a : V ≃+ W :=
    { σ with
      map_add' := by
        intro x y
        obtain ⟨g,rfl⟩ := hs.2 x
        obtain ⟨k,rfl⟩ := hs.2 y
        change σ _ = σ _ + σ _
        rw [← s.add,he,he,he,map_mul,t.add] }
  exact
    { a with
      map_smul' := by
        intro z v
        change a (z • v) = z • a v
        rw [← ZMod.natCast_zmod_val z,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul] }

omit [Finite V] [Finite W] in
theorem reindex_at (s : Flags.Flat.Shift G V) (t : Flags.Flat.Shift J W)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) (e : G ≃* J) (g : G) :
    reindex p s t hs ht e (s.move g) = t.move (e g) := by
  let l := Equiv.ofBijective s.move hs
  change t.move (e (l.symm (l g))) = _
  rw [l.symm_apply_apply]

theorem reindex_action (s : Flags.Flat.Shift G V) (t : Flags.Flat.Shift J W)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) (e : G ≃* J)
    (g : G) (a : M p R V) :
    rename p R (reindex p s t hs ht e) (rep p R s g a) =
      rep p R t (e g) (rename p R (reindex p s t hs ht e) a) := by
  let t' : Flags.Flat.Shift G W := ⟨fun g => t.move (e g),fun g k => by rw [map_mul,t.add]⟩
  have he := rename_action p R s t' (reindex p s t hs ht e)
    (reindex_at p s t hs ht e) g a
  rw [he,translation_rep,translation_rep p R t]
  change (translation p R (t.move (e g⁻¹))).toLinearMap _ = _
  rw [map_inv]

theorem covariant (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move) (e : G ≃* G) :
    ∃ l : M p R V ≃ₗ[R] M p R V, ∀ g a,
      l (rep p R s g a) = rep p R s (e g) (l a) :=
  ⟨_,reindex_action p R s s hs hs e⟩

theorem rep_fixed (s : Flags.Flat.Shift G V) (U : Submodule (ZMod p) V) (e : G ≃ U)
    (he : ∀ g, s.move g = (e g).val) : Norms.fixed (rep p R s) = fixed p R U := by
  ext x
  rw [fixed_iff]
  change (∀ g, rep p R s g x = x) ↔ _
  simp_rw [translation_rep,he,LinearEquiv.coe_toLinearMap]
  constructor
  · intro h u
    obtain ⟨g,rfl⟩ := ((Equiv.inv G).trans e).surjective u
    exact h g
  · exact fun h g => h (e g⁻¹)

theorem rep_norm [Fintype G] (s : Flags.Flat.Shift G V) (U : Submodule (ZMod p) V)
    (e : G ≃ U) (he : ∀ g, s.move g = (e g).val) : (rep p R s).norm = norm p R U := by
  let := Fintype.ofFinite U
  rw [norm_sum]
  change (∑ g, rep p R s g) = _
  simp_rw [translation_rep,he]
  exact Equiv.sum_comp ((Equiv.inv G).trans e) (fun u => (translation p R u.val).toLinearMap)

end Affine

end
end CommutingLifts.LieVertices.Relative
