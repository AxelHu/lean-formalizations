module
public import CommutingLifts.LieVerticesLocalMove
public import CommutingLifts.LieVerticesWeylAction

/-!
# Global and Brauer homology representations for complexes with a local permutation basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X


open Actual

variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
variable {d : Matrix X X K} (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0)

include hd hb in
theorem fixed_entries (a : P) (i j : X) : d (a • i) (a • j) = d i j := by
  have h := hd a.val
  rw [hb a] at h
  change d (toPerm a i) (toPerm a j) = _
  rw [← right_entry (toPerm a) d,h,left_entry]

include hd hb in
theorem fixed_cycle : Moves P d := stable (fixed_entries hb hd)

def weyl (hb : Based P ρ) (hp : IsPGroup p P) :
    Weyl P →* Matrix F F K :=
  QuotientGroup.lift _ (residual hb hp) (fun g hg =>
    residual_trivial hb hp g (Subgroup.mem_subgroupOf.mp hg))

include hd in
theorem commutes (g : Weyl P) : cut P d * weyl hb hp g = weyl hb hp g * cut P d := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  change cut P d * cut P (ρ a.val) = cut P (ρ a.val) * cut P d
  rw [← cut_mul hp (fixed_cycle hb hd) (moves hb a),
    ← cut_mul hp (moves hb a) (fixed_cycle hb hd),hd]

def lift (hd : ∀ g : G, d * ρ g = ρ g * d) : G →* cycles d where
  toFun g := ⟨ρ g,hd g⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g f := Subtype.ext (map_mul ρ g f)

def hom (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0) :
    Representation K G (Homology (lin d)) :=
  (read sq (LinearEquiv.refl K _)).toMonoidHom.comp (lift hd)

theorem on_homology (g : G) :
    read sq (hom hd sq).asModuleEquiv.symm (lift hd g) =
      act K G (hom hd sq).asModule g := by
  rw [read_conjugate]
  let r := hom hd sq
  ext a
  change r.asModuleEquiv.symm (r g (r.asModuleEquiv a)) =
    MonoidAlgebra.of K G g • a
  rw [r.asModuleEquiv_symm_map_rho,r.asModuleEquiv.symm_apply_apply]

abbrev localHom (hb : Based P ρ) (hp : IsPGroup p P)
    (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0) :=
  hom (commutes hb hp hd) (cut_square hp (fixed_cycle hb hd) sq)

end LocalBasis

end LieVertices

end
end CommutingLifts
