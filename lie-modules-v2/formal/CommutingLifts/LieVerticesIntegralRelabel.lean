module
public import CommutingLifts.LieVerticesIntegralLeibniz
public import CommutingLifts.LieVerticesSeamNatural

/-!
# Naturality of cuts and of the missing-complement interval
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral.Split

variable {D : Type} [Lattice D] {l z r : D}
variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)

variable (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)

open Send

def relabel (g : D ≃o D) (gl : g l = l) (gr : g r = r) : Chain l r ≃ Chain l r :=
  Equiv.ofBijective (send g.toOrderEmbedding gl gr)
    ⟨Send.injective _ _ _,fun y => Send.range _ _ _ y fun i _ => g.surjective i⟩

theorem mem (x : Chain l r) (i : D) :
    g i ∈ (relabel g gl gr x).val ↔ i ∈ x.val := Send.mem _ gl gr x i

def rename (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)
    (y : Complement l z r) : Complement l z r :=
  ⟨g y.val,by simpa only [map_sup,gz,gr] using congrArg g y.property.1,
    by simpa only [map_inf,gz,gl] using congrArg g y.property.2⟩

def turn (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)
    (i : Pair l z r) : Pair l z r :=
  ⟨rename g gl gz gr i.1,send g.toOrderEmbedding gl rfl i.2.1,
    send g.toOrderEmbedding rfl gr i.2.2⟩

theorem join_turn (i : Pair l z r) :
    join (turn g gl gz gr i) = relabel g gl gr (join i) :=
  (Send.concatenate g.toOrderEmbedding gl rfl gr i.2.1 i.2.2).symm

include gz in
theorem has (x : Chain l r) :
    (∃ y : Complement l z r, hits y (relabel g gl gr x)) ↔
      ∃ y : Complement l z r, hits y x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha⟩ := g.surjective y.val
    refine ⟨⟨a,g.injective ?_,g.injective ?_⟩,(mem g gl gr x a).mp (ha.symm ▸ hy)⟩
    · rw [map_sup,ha,gz,y.property.1,gr]
    · rw [map_inf,ha,gz,y.property.2,gl]
  rintro ⟨y,hy⟩
  exact ⟨rename g gl gz gr y,(mem g gl gr x _).mpr hy⟩

include gz in
theorem gap {x : Chain l r} {a b : D} (h : Gap z x a b) :
    Gap z (relabel g gl gr x) (g a) (g b) := by
  refine ⟨(mem g gl gr _ _).mpr h.left,(mem g gl gr _ _).mpr h.right,
    by rw [← gz,← map_sup,h.joins,gr],?_,?_,?_⟩
  · intro j hj htop
    obtain ⟨i,rfl⟩ := g.surjective j
    rw [← gr,← gz,← map_sup] at htop
    exact g.monotone (h.least _ ((mem g gl gr _ _).mp hj) (g.injective htop))
  · rw [← gz,← map_inf,g.le_iff_le]
    exact h.misses
  intro j hj hm
  obtain ⟨i,rfl⟩ := g.surjective j
  rw [← gz,← map_inf,g.le_iff_le] at hm
  exact g.monotone (h.last _ ((mem g gl gr _ _).mp hj) hm)

end Flags.Integral.Split

end LieVertices

end
end CommutingLifts
