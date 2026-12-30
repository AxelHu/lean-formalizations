module
public import CommutingLifts.LieProportionsScalar
public import CommutingLifts.LieProportionsNonzero
public import CommutingLifts.LieProportionsRetained
public import Mathlib.Algebra.Field.ZMod

/-!
# Both uniform proportions for the same prime-field idempotent and all extensions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Generators

open Place Split Module Series Radius MonoidAlgebra

variable {K L : Type} [Field K] [Field L] {p n : ℕ}

theorem Supply.retained_after (s : Supply K p n) {e : Regular K n} (h : Cover (dyn K n) e)
    (φ : K →+* L) (m : ℕ) :
    kept (generator m p) n ≤ (tensorRank (Fin (m+2)) (mapRingHom _ φ e) : ℝ) :=
  (s.retained h m).trans (Nat.cast_le.mpr (extension_rank_le _ φ _))

def Witt (L : Type) [Field L] (n : ℕ) : Prop :=
  ∀ m : ℕ, n * finrank L (lie L (Fin (m+2)) n) ≤ (m+2)^n

/-- Maximality is formulated in the actual labelled ideal. -/
structure MaximalLie (e : Regular L n) : Prop where
  idempotent : IsIdempotentElem e
  sub : ∀ A : Type, space A e ≤ lie L A n
  projection : ∀ A : Type, IsIdempotentElem (place A e)
  projective : Module.Projective (Regular L n) (principal e)
  sum : principal e ⊔ rest (dyn L n) e = principal (dyn L n)
  disjoint : Disjoint (principal e) (rest (dyn L n) e)
  projective_free_complement : ∀ I : Ideal (Regular L n), I ≤ rest (dyn L n) e →
    Module.Projective (Regular L n) I → I = ⊥
  maximal : ∀ I : Ideal (Regular L n), I ≤ principal (dyn L n) →
    Module.Projective (Regular L n) I → finrank L I ≤ finrank L (principal e)

theorem maximal_lie {e : Regular L n} (he : Cover (dyn L n) e) : MaximalLie e := by
  obtain ⟨hp,hd,hs⟩ := he.decomposition
  exact ⟨he.idem,fun _ => space_le he.mem, fun _ => place_idem _ he.idem, hp, hs, hd,
    he.projective_free, he.projective_rank⟩

theorem lie_extension_rank (φ : K →+* L) (A : Type) [Fintype A] (n : ℕ) :
    finrank L (lie L A n) = finrank K (lie K A n) := by
  rw [lie,lie,space_rank,space_rank,← dyn_change φ n,extension_rank]

theorem Supply.after_field (s : Supply K p n) {e : Regular K n}
    (h : Cover (dyn K n) e) (hp : 2 ≤ p) (hn : n ≠ 0) (hw : Witt K n) (φ : K →+* L) :
    let t := mapRingHom _ φ e
    MaximalLie t ∧
      1 - (finrank L (principal t) : ℝ) / (n-1).factorial ≤ 560 * (n * ((100:ℝ)/101)^n) ∧
      ∀ m : ℕ, 1 - (finrank L (space (Fin (m+2)) t) : ℝ) / finrank L (lie L (Fin (m+2)) n) ≤
        560 * (n * ((100:ℝ)/101)^n) := by
  have h' := h.change φ
  rw [dyn_change] at h'
  refine ⟨maximal_lie h', ?_, fun m => ?_⟩
  · rw [← labelled_principal]
    exact labelled_fraction _ hp hn (s.retained_after h φ)
  · rw [lie_extension_rank φ,space_rank,extension_rank,← space_rank]
    exact s.lie_bound h hp hn m (lie_pos K m hn) (hw m)

/-- The two bounds of Theorem 1.1 in coordinates. Only the generator and
    ordinary Witt inputs over the prime field are needed. -/
theorem both_proportions (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (s : Supply (ZMod p) p n) (hw : Witt (ZMod p) n) :
    ∃ e : Regular (ZMod p) n, ∀ (L : Type) [Field L] [CharP L p],
      let t := mapRingHom _ (ZMod.castHom (dvd_refl p) L) e
      MaximalLie t ∧
        1 - (finrank L (principal t) : ℝ) / (n-1).factorial ≤ 560 * (n * ((100:ℝ)/101)^n) ∧
        ∀ m : ℕ, 1 - (finrank L (space (Fin (m+2)) t) : ℝ) / finrank L (lie L (Fin (m+2)) n) ≤
          560 * (n * ((100:ℝ)/101)^n) := by
  obtain ⟨e,he⟩ := cover_exists (dyn (ZMod p) n)
  refine ⟨e, ?_⟩
  intro L _ _
  exact s.after_field he (Fact.out : p.Prime).two_le hn hw (ZMod.castHom (dvd_refl p) L)

end Generators

end LieProportions

end
end CommutingLifts
