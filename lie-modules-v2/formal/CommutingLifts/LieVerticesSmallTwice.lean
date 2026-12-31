module

public import CommutingLifts.LieVerticesSmallPairs
public import CommutingLifts.LieVerticesSmallCoverage

/-!
# Exactly one factor of two

When n = 2m and m is odd, the order-two row is the only possible
one. The fixed-flag theorem supplies the necessary support and
the word comparison supplies that row. The classification here
has no geometric input.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module Flags.Partition Selected

variable {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n} (F : Word.Frame P z m)

include F in
theorem frame_support : Supported P (Letter n) 2 := by
  refine ⟨?_,?_,?_⟩
  · intro g h
    apply Subtype.ext
    change g.val * h.val = h.val * g.val
    rcases (F.pair.mem _).mp g.property with hg | hg <;>
      rcases (F.pair.mem _).mp h.property with hh | hh <;> simp [hg,hh]
  · intro g
    apply Subtype.ext
    change g.val ^ 2 = 1
    rcases (F.pair.mem _).mp g.property with hg | hg <;> simp [hg,pow_two,F.pair.sq]
  · intro g x hx
    apply Subtype.ext
    rcases (F.pair.mem _).mp g.property with hg | hg
    · exact hg
    · obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
      change g.val (F.e (i,b)) = F.e (i,b) at hx
      rw [hg,F.flip] at hx
      have he := congrArg Prod.snd (F.e.injective hx)
      cases b <;> contradiction

variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι]

theorem twice_odd (D : Parts K (Sn n) (lie K n) ι)
    (hm : 1 ≤ m) (ho : ¬2 ∣ m) (hn : n = 2*m) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ m ≤ 3 := by
  obtain ⟨P,z,⟨F⟩⟩ := exists_frame hm hn
  let Q : Fin 1 → Subgroup (Sn n) := fun _ => P
  have hcard (i : Fin 1) : Nat.card (Q i) = 2 ^ (1-i.val) := by
    rw [show i.val = 0 by omega]
    exact frame_card F
  have hrow (i : Fin 1) : Row K (2^i.val*m) (D.Occurs (Q i)) := by
    rw [show i.val = 0 by omega,pow_zero,one_mul]
    exact pair_row F D
  have he : n = 2^1*m := by simpa using hn
  rw [table_from_comparisons D le_rfl hm ho he Q hcard (fun _ => frame_support F) hrow,
    table_iff Nat.prime_two le_rfl hm he]
  exact and_iff_left (fun i hi hi' => by omega)

theorem six_indecomposable (D : Parts K (Sn 6) (lie K 6) ι) :
    Indecomposable (GroupRing K 6) (projectiveFreePart D) :=
  (twice_odd D (m := 3) (by decide) (by decide) rfl).mpr le_rfl

end
end CommutingLifts.LieVertices.Small
