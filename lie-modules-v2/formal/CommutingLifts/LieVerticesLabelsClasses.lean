module
public import CommutingLifts.LieVerticesLabelsMarker
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Trace forms detected on conjugacy classes with no cycle length divisible by the characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin Equiv
namespace Labels

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime]

local notation "R" => GroupRing K n
local notation "Sn₀" => Sn n
local notation "η" => Fintype.card (Letter n)

abbrev Classes (n p : ℕ) := ↥(Nat.Partition.restricted n (¬ p ∣ ·))
abbrev Shapes (n p : ℕ) := ↥(Nat.Partition.countRestricted n p)

def forms (K : Type) [Field K] (p n : ℕ) : Submodule K (GroupRing K n →ₗ[K] K) where
  carrier := {f | (∀ g : Sn n, f (MonoidAlgebra.of K _ (g^p)) = f (MonoidAlgebra.of K _ g)) ∧
    ∀ g h : Sn n, IsConj g h → f (MonoidAlgebra.of K _ g) = f (MonoidAlgebra.of K _ h)}
  zero_mem' := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  add_mem' a b := ⟨fun g => congrArg₂ (·+·) (a.1 g) (b.1 g),
    fun g h t => congrArg₂ (·+·) (a.2 g h t) (b.2 g h t)⟩
  smul_mem' a _ b := ⟨fun g => congrArg (a • ·) (b.1 g),
    fun g h t => congrArg (a • ·) (b.2 g h t)⟩

def form (K : Type) [Field K] (p n : ℕ) [Fact p.Prime] [CharP K p]
    (D : Type) [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [FiniteDimensional K D] : forms K p n := by
  refine ⟨character K n D,?_,?_⟩
  · intro g
    let ρ := act K (Sn n) D
    change LinearMap.trace K D (ρ (g^p)) = LinearMap.trace K D (ρ g)
    rw [map_pow,SplitSym.trace_pow_p]
    exact SplitSym.trace_fixed ρ g
  · intro g h hc
    exact SplitSym.trace_conjugate (act K (Sn n) D) hc

def sample (p n : ℕ) (u : Classes (Fintype.card (Letter n)) p) : Sn n :=
  if h : ∃ g : Sn n, g.partition = u.val then h.choose else 1

theorem in_classes (g : Sn n) (hg : ¬p ∣ orderOf g) :
    g.partition ∈ Nat.Partition.restricted η (¬ p ∣ ·) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi hd
  rw [Perm.parts_partition] at hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact hg (hd.trans (Perm.dvd_of_mem_cycleType hi))
  · have hi' : i = 1 := Multiset.eq_of_mem_replicate hi
    exact (Fact.out : Nat.Prime p).not_dvd_one (hi' ▸ hd)

def read (K : Type) [Field K] (p n : ℕ) :
    forms K p n →ₗ[K] (Classes (Fintype.card (Letter n)) p → K) where
  toFun f u := f.val (MonoidAlgebra.of K _ (sample p n u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective : Function.Injective (read K p n) := by
  intro a b h
  have h₀ (g : Sn n) : a.val (MonoidAlgebra.of K _ g) = b.val (MonoidAlgebra.of K _ g) := by
    generalize he : orderOf g = k
    induction k using Nat.strong_induction_on generalizing g with
    | ind k ih =>
      by_cases hg : p ∣ orderOf g
      · have hm := SplitSym.order_decrease g hg
        rw [he] at hm
        exact (a.property.1 g).symm.trans ((ih _ hm (g^p) rfl).trans (b.property.1 g))
      let u : Classes η p := ⟨g.partition,in_classes g hg⟩
      have hs : (sample p n u).partition = g.partition := by
        have hu : ∃ z : Sn n, z.partition = u.val := ⟨g,rfl⟩
        rw [sample,dite_eq_left hu]
        exact hu.choose_spec
      have hc := Perm.partition_eq_of_isConj.mpr hs
      exact (a.property.2 _ _ hc).symm.trans ((congrFun h u).trans (b.property.2 _ _ hc))
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g => exact h₀ g
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul t x hx => rw [map_smul,map_smul,hx]

end Labels

end LieVertices

end
end CommutingLifts
