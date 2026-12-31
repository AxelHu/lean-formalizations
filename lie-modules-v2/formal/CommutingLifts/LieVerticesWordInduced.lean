module
public import CommutingLifts.LieVerticesWordCode

/-!
# The induced left ideal and its generators as sums of opposite combs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open Dynkin Actual MonoidAlgebra Equiv

variable {K : Type} [Field K] {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n}

namespace Frame

variable (F : Frame P z m)


open Submodule

def push (F : Frame P z m) : GroupRing K m →ₐ[K] MonoidAlgebra K (Weyl P) :=
  mapDomainAlgHom K K F.includeBlocks

theorem formula (r : GroupRing K m) :
    F.code (F.push r) = subst F.side (spell (standard m) r) +
      subst z (subst F.side (spell (standard m) r)) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    let p : NormGroup P := ⟨F.blocks g,F.in_normalizer _⟩
    have hd : F.trans p = ((standard m).map g).map F.side := by
      rw [trans,base,List.map_map,List.map_map]
      exact List.map_congr_left fun i _ => F.on_blocks g i false
    have he : F.push (of K _ g) = of K _ (toWeyl P p) := by
      change mapDomain F.includeBlocks (of K _ g) = _
      rw [of_apply,mapDomain_single]
      rfl
    rw [he,F.code_atom,F.atom_rep,both,hd,spell_atom,subst_word,subst_word]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,map_add,map_add,add_add_add_comm]
  | smul r x hx => rw [map_smul,map_smul,hx,smul_add,map_smul,map_smul,map_smul]

def generator (K : Type) [Field K] (F : Frame P z m) :=
  F.push (omegaElement K m)

def target (K : Type) [Field K] (F : Frame P z m) :
    Submodule (MonoidAlgebra K (Weyl P)) (MonoidAlgebra K (Weyl P)) :=
  span _ {F.generator K}

def includeTarget (K : Type) [Field K] (F : Frame P z m) :
    F.target K →ₗ[K] W K (Letter n) :=
  F.code.comp ((F.target K).subtype.restrictScalars K)

theorem include_faithful : Function.Injective (F.includeTarget K) :=
  F.injective.comp Subtype.val_injective

theorem action (g : NormGroup P) (u : F.target K) :
    F.includeTarget K (act K _ _ (toWeyl P g) u) = subst g.val (F.includeTarget K u) :=
  F.translate _ u.val

def cyclic (K : Type) [Field K] (F : Frame P z m) (g : NormGroup P) : F.target K :=
  ⟨of K _ (toWeyl P g) * F.generator K,mem_span_singleton.mpr ⟨of K _ (toWeyl P g),rfl⟩⟩

theorem generator_word : F.code (F.generator K) =
    comb K F.base + comb K (F.base.map z) := by
  rw [generator,F.formula,omega F.pos,subst_comb,subst_comb]; rfl

theorem on_cyclic (g : NormGroup P) :
    F.includeTarget K (F.cyclic K g) =
      comb K (F.trans g) + comb K ((F.trans g).map z) := by
  change F.code (of K _ (toWeyl P g) * F.generator K) = _
  rw [F.translate,F.generator_word,map_add,subst_comb,subst_comb,trans,List.map_map,List.map_map,
    show g.val ∘ z = z ∘ g.val from congrArg DFunLike.coe (Involution.central F.pair g)]

theorem span_cyclic {S : Submodule K (W K (Letter n))}
    (hc : ∀ g, F.includeTarget K (F.cyclic K g) ∈ S) (u : F.target K) :
    F.includeTarget K u ∈ S := by
  change F.code u.val ∈ S
  obtain ⟨x,hx⟩ := mem_span_singleton.mp u.property
  change x * F.generator K = u.val at hx
  rw [← hx]
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact hc g
  | add x y hx hy => rw [add_mul,map_add];exact add_mem hx hy
  | smul r a ha => rw [Algebra.smul_mul_assoc,map_smul];exact smul_mem _ r ha

end Frame

end Word

end LieVertices

end
end CommutingLifts
