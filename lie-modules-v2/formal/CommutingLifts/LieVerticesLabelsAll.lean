module
public import CommutingLifts.LieVerticesLabelsNames

/-!
# The actual Green table indexed by regular partitions with exact ranks.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin Polytabloid
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
open scoped Matrix
namespace Labels

variable {K ι : Type} [Field K] [Fintype ι] {n t : ℕ}
    {P : Subgroup (Sn n)} {d : Parts K (Sn n) (lie K n) ι}
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : Catalogue.ListAt t P d)

local notation "R" => GroupRing K t
local notation "A" => GroupRing K n
open Flags.Partition.Normal

include a in
theorem sum_ranks : Fintype.card (d.Occurs P) =
    ∑ u : Shapes t p, (paired (K := K) p t u).rank := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (name p a)),Fintype.card_sigma]
  exact sum_congr rfl (fun u _ => (name_rank p a u).2)

theorem appears (u : Shapes t p) :
    u ∈ Set.range (name p a) ↔ 0 < (paired (K := K) p t u).rank := by
  rw [← (name_rank p a u).2,Fintype.card_pos_iff]
  exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x,hx⟩ => ⟨x,hx⟩⟩

structure Named : Prop where
  head : ∀ x, Covers K (name p a x) (a.label x.val)
  same : ∀ x y, name p a x = name p a y ↔
    Nonempty (d.summand x.val ≃ₗ[A] d.summand y.val)
  rank : ∀ u : Shapes t p,
    (gram (K := K) p t u).rank = finrank K (irreducible K u) ∧
    Fintype.card {x : d.Occurs P // name p a x = u} = (paired (K := K) p t u).rank
  support : ∀ u, u ∈ Set.range (name p a) ↔ 0 < (paired (K := K) p t u).rank
  total : Fintype.card (d.Occurs P) = ∑ u : Shapes t p, (paired (K := K) p t u).rank

theorem named : Named p a :=
  ⟨name_spec p a,same_name p a,name_rank p a,appears p a,sum_ranks p a⟩

theorem all_labels (d : Parts K (Sn n) (lie K n) ι)
    (hn : 1 ≤ n) (s : Supported P (Letter n) p)
    (count : Nat.card (Index P (Letter n)) = t) :
    ∃ (B : Grid P (Letter n)) (e : Index P (Letter n) ≃ Letter t)
      (L : Catalogue.ListAt t P d), Named p L ∧ Green.Concludes s K B e d L := by
  obtain ⟨B,e,L,hL⟩ := Green.green s K d hn count
  exact ⟨B,e,L,named p L,hL⟩

end Labels

end LieVertices

end
end CommutingLifts
