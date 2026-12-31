module
public import CommutingLifts.LieVerticesTranslationSections
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Signs of the two independent permutations and of the translation blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition.Normal.Grid
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

variable (K : Type) [Field K]

def parity (U : Type) [Fintype U] [DecidableEq U] : Perm U →* K where
  toFun v := ((v.sign : ℤ) : K)
  map_one' := by rw [map_one,Units.val_one,Int.cast_one]
  map_mul' u v := by rw [map_mul,Units.val_mul,Int.cast_mul]

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem parity_transport (e : U ≃ V) (g : Perm U) :
    parity K V (e.permCongr g) = parity K U g := by
  change ((Perm.sign (e.permCongr g) : ℤ) : K) = _
  rw [Perm.sign_permCongr]
  rfl

theorem block_parity (u : Perm U) (v : Perm V) :
    parity K (U × V) (u.prodCongr v) =
      parity K U u ^ Fintype.card V * parity K V v ^ Fintype.card U := by
  have h : u.prodCongr v =
      (prodComm V U).permCongr (prodCongrRight fun _ : V => u) *
        (prodCongrRight fun _ : U => v : Perm (U × V)) := by
    apply Equiv.ext
    rintro ⟨x,y⟩
    rfl
  rw [h,map_mul,parity_transport]
  change ((Perm.sign (prodCongrRight fun _ : V => u) : ℤ) : K) *
    ((Perm.sign (prodCongrRight fun _ : U => v) : ℤ) : K) = _
  simp only [Perm.sign_prodCongrRight,prod_const,card_univ,Units.val_pow_eq_pow_val,Int.cast_pow]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem parity_power (v : Perm U) (r : ℕ) :
    parity K U v ^ p ^ r = parity K U v := by
  rw [← iterateFrobenius_def]
  exact map_intCast (iterateFrobenius K p r) (v.sign : ℤ)

theorem parity_trivial (v : Perm U) (r : ℕ) (hr : v ^ p ^ r = 1) :
    parity K U v = 1 := by
  rw [← parity_power K p v r,← map_pow,hr,map_one]

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
