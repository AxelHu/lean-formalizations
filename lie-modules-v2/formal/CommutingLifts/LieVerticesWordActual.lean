module
public import CommutingLifts.LieVerticesWordOmega

/-!
# The two-root description inside the actual symmetric group ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [Field K] {n m : ℕ}


open Submodule Actual

def readLie (K : Type) [Field K] (n : ℕ) : lie K n →ₗ[K] W K (Letter n) :=
  (spell (standard n)).comp ((lie K n).subtype.restrictScalars K)

theorem faithful : Function.Injective (readLie K n) :=
  spell_faithful.comp (Subtype.val_injective)

theorem read_action (g : Sn n) (x : lie K n) :
    readLie K n (act K _ _ g x) = subst g (readLie K n x) :=
  left (standard n) g x.val

theorem has_comb (hn : 1 ≤ n) (v : List (Letter n)) (hv : v.Perm (standard n)) :
    comb K v ∈ LinearMap.range (readLie K n) := by
  obtain ⟨g,rfl⟩ := realize hv
  let u : lie K n := ⟨omegaElement K n,mem_span_singleton_self _⟩
  have he : readLie K n u = comb K (standard n) := omega hn
  exact ⟨act K _ _ g u, by rw [read_action,he,subst_comb]⟩

theorem has_bracket (hn : 1 ≤ n) (x y : List (Letter n)) (hx : x ≠ [])
    (hp : (x ++ y).Perm (standard n)) :
    bracket (comb K x) (comb K y) ∈ LinearMap.range (readLie K n) := by
  refine (span_le.mpr ?_ : span K (comb K '' {w | w.Perm (x ++ y)}) ≤
    LinearMap.range (readLie K n)) (closed x y hx)
  rintro _ ⟨v,hv,rfl⟩
  exact has_comb hn v (List.Perm.trans hv hp)

theorem read_induction {S : Submodule K (W K (Letter n))} (hn : 1 ≤ n)
    (h : ∀ v : List (Letter n), v.Perm (standard n) → comb K v ∈ S)
    (u : lie K n) : readLie K n u ∈ S := by
  change spell (standard n) u.val ∈ S
  obtain ⟨a,ha⟩ := mem_span_singleton.mp u.property
  change a * omegaElement K n = u.val at ha
  rw [← ha]
  clear ha
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [left,omega hn,subst_comb]
    exact h _ (list_perm _)
  | add x y hx hy => rw [add_mul,map_add]; exact add_mem hx hy
  | smul r x hx => rw [Algebra.smul_mul_assoc,map_smul]; exact smul_mem _ _ hx

theorem forks (hn : 1 ≤ n) {a b : Letter n} (hab : a ≠ b) :
    LinearMap.range (readLie K n) = pairsSpan K a b (standard n) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    apply read_induction hn _ u
    intro v hv
    exact pairs_move (split hab (hv.mem_iff.mpr (complete _)) (hv.mem_iff.mpr (complete _))) hv
  · apply span_le.mpr
    rintro _ ⟨x,y,hxy,rfl⟩
    exact has_bracket hn _ _ (by simp) hxy

abbrev Fork (a b : Letter n) := Cut a b (standard n)

theorem expand (hn : 1 ≤ n) {a b : Letter n} (hab : a ≠ b) (u : lie K n) :
    ∃ f : Fork a b → K, ∑ i, f i • i.vec K = readLie K n u := by
  apply Cut.coefficients
  rw [← forks hn hab]
  exact ⟨u,rfl⟩

theorem fork_mem (hn : 1 ≤ n) {a b : Letter n} (i : Fork a b) :
    i.vec K ∈ LinearMap.range (readLie K n) :=
  has_bracket hn (a :: i.x) _ (by simp) i.all

end Word

end LieVertices

end
end CommutingLifts
