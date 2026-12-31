module

public import CommutingLifts.LieVerticesSmithBasisAction

/-!
# The theorem on a lattice supplied with a signed basis

Transport an arbitrary Smith basis of the original operator
to the coordinate model. The original diagonal entries are
unchanged. In the unsigned case transfer saturation itself.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Signs Dynkin

section Change

variable {V W ι : Type} [AddCommGroup V] [AddCommGroup W]
    {F : End ℤ V} {T : End ℤ W} (e : V ≃ₗ[ℤ] W)
    (h : e.toLinearMap.comp F = T.comp e.toLinearMap)

include h in
theorem change_range : F.range.map e.toLinearMap = T.range := by
  rw [← LinearMap.range_comp,h]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)

def change_basis {r : ℕ} (b : Basis.SmithNormalForm F.range ι r)
    (he : e.toLinearMap.comp F = T.comp e.toLinearMap) :
    Basis.SmithNormalForm T.range ι r where
  bM := b.bM.map e
  bN := b.bN.map (e.ofSubmodules _ _ (change_range e he))
  f := b.f
  a := b.a
  snf i := by
    change e (b.bN i).val = b.a i • e (b.bM (b.f i))
    rw [b.snf,map_smul]

include h in
theorem change_saturated (hs : Saturated T.range) : Saturated F.range := by
  rw [saturated_iff] at hs ⊢
  intro v d hd hv
  have hv' : e v ∈ T.range := by
    apply hs _ d hd
    rw [← map_smul,← change_range e h]
    exact ⟨_,hv,rfl⟩
  rw [← change_range e h] at hv'
  obtain ⟨y,hy,he⟩ := hv'
  exact e.injective he ▸ hy

end Change

variable {n : ℕ} {X V : Type} [MulAction (Sn n) X] [Fintype X] [AddCommGroup V]
    (ρ : Representation ℤ (Sn n) V) (b : Basis X ℤ V)

theorem unsigned_in_basis (hn : 1 ≤ n) (h : LocalPowers (lieRep ℤ n))
    (hb : ∀ (g : Sn n) (x : X), ρ g (b x) = b (g • x)) :
    Saturated (ρ.asAlgebraHom (element ℤ n)).range := by
  have hm := (plain (Sn n) X).matrix_in_basis ρ b (fun g x => by simp [plain,hb]) (element ℤ n)
  exact change_saturated b.equivFun hm ((smith_intro hn h).2.1 X .left)

theorem signed_in_basis (s : Signs (Sn n) X) (hn : 1 ≤ n) (h : LocalPowers (lieRep ℤ n))
    (hb : ∀ (g : Sn n) (x : X), ρ g (b x) = (s.sign g x).val • b (g • x))
    {ι : Type} [Fintype ι] {r : ℕ}
    (c : Basis.SmithNormalForm (ρ.asAlgebraHom (element ℤ n)).range ι r) :
    r = rationalRank .left s (element ℤ n) ∧
    (∀ i, (c.a i).natAbs = 1 ∨ (c.a i).natAbs = 2) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 1} =
      rationalRank .left (plain (Sn n) X) (element ℤ n) ∧
    Fintype.card {i : Fin r // (c.a i).natAbs = 2} =
      rationalRank .left s (element ℤ n) - rationalRank .left (plain (Sn n) X) (element ℤ n) := by
  let c' := change_basis b.equivFun c (s.matrix_in_basis ρ b hb (element ℤ n))
  have he := dynkin_profile hn h .left s c'
  exact ⟨he.rank,he.factors,he.ones,he.twos⟩

end
end CommutingLifts.LieVertices.Smith
