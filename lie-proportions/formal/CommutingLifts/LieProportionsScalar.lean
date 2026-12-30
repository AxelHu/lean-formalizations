module
public import CommutingLifts.LieProportionsIndependent
public import CommutingLifts.LieProportionsDynkin

/-!
# Preserving independent columns of the word operator after a change of field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module MonoidAlgebra

variable {K L A J : Type} [Field K] [Field L] {n : ℕ}

def extendWord (φ : K →+* L) : Tensors K A n →+ Tensors L A n :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

theorem extend_basis (φ : K →+* L) (w : Fin n → A) :
    extendWord φ (basisWord K w) = basisWord L w := by
  rw [extendWord,basisWord,Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_single]
  change Finsupp.single w (φ 1) = _
  rw [map_one]
  rfl

theorem extend_smul (φ : K →+* L) (r : K) (x : Tensors K A n) :
    extendWord φ (r • x) = φ r • extendWord φ x := by
  ext w
  change φ ((r • x) w) = _
  rw [_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
  rfl

theorem extend_sub (φ : K →+* L) (a : Regular K n) (w : Fin n → A) :
    extendWord φ (substitute w a) = substitute w (mapRingHom _ φ a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [map_basis,sub_perm,sub_perm,extend_basis]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [map_smul,extend_smul,hx,coeff_smul_map,map_smul]

theorem extend_place (φ : K →+* L) (a : Regular K n) (x : Tensors K A n) :
    extendWord φ (place A a x) = place A (mapRingHom _ φ a) (extendWord φ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single w r =>
    have he : Finsupp.single w r = r • basisWord K w := by
      rw [basisWord,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,extend_smul,extend_smul,extend_basis,map_smul,on_word,on_word,extend_sub]

def extendDual (φ : K →+* L) (f : Tensors K A n →ₗ[K] K) :
    Tensors L A n →ₗ[L] L := Finsupp.linearCombination L (fun w => φ (f (basisWord K w)))

theorem dual_pair (φ : K →+* L) (f : Tensors K A n →ₗ[K] K) (x : Tensors K A n) :
    extendDual φ f (extendWord φ x) = φ (f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single w r =>
    have he : Finsupp.single w r = r • basisWord K w := by
      rw [basisWord,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,extend_smul,extend_basis,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul]
    rw [extendDual,basisWord,Finsupp.linearCombination_single,one_smul]

theorem extend_independent (φ : K →+* L) [Fintype J] {v : J → Tensors K A n}
    (hv : LinearIndependent K v) : LinearIndependent L (fun i => extendWord φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  obtain ⟨f,hf⟩ := Necklaces.Tree.coordinates hv i
  have h := congrArg (extendDual φ f) hr
  rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ _)] at h
  · rwa [map_smul,dual_pair,hf,ite_eq_left rfl,map_one,smul_eq_mul,mul_one] at h
  · intro j _ hj
    rw [map_smul,dual_pair,hf,ite_eq_right hj,map_zero,smul_zero]

theorem lower_of_transport {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M]
    [Module L N] (U : Submodule K M) (V : Submodule L N) [Module.Finite K U]
    [Module.Finite L V] (g : M → N) (hg : ∀ x ∈ U, g x ∈ V)
    (hi : ∀ {m : ℕ} {v : Fin m → M}, LinearIndependent K v →
      LinearIndependent L (fun i => g (v i))) :
    finrank K U ≤ finrank L V := by
  have : Module.Free K U := Module.Free.of_divisionRing K U
  let b := finBasis K U
  let w : Fin (finrank K U) → V := fun i => ⟨g (b i).val,hg _ (b i).property⟩
  have hv : LinearIndependent K (fun i => (b i).val) :=
    b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have hw : LinearIndependent L w := LinearIndependent.of_comp V.subtype (hi hv)
  have hcard := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact hcard

theorem extension_rank_le (A : Type) [Fintype A] (φ : K →+* L) (a : Regular K n) :
    tensorRank A a ≤ tensorRank A (mapRingHom _ φ a) := by
  refine lower_of_transport (place A a).range (place A (mapRingHom _ φ a)).range
    (extendWord φ) ?_ (fun h => extend_independent φ h)
  rintro _ ⟨x,rfl⟩
  rw [extend_place]
  exact LinearMap.mem_range_self _ _

theorem old_column {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module L N]
    (U : Submodule K M) [Module.Finite K U] (φ : K →+* L) (g : M →+ N)
    (h : ∀ r x, g (r • x) = φ r • g x) :
    ∃ q : (Fin (finrank K U) →₀ L) →ₗ[L] N, ∀ x ∈ U, g x ∈ q.range := by
  have : Module.Free K U := Module.Free.of_divisionRing K U
  let b := finBasis K U
  let q := Finsupp.linearCombination L (fun i => g (b i).val)
  refine ⟨q, ?_⟩
  intro x hx
  have hu := congrArg U.subtype (b.sum_repr ⟨x,hx⟩)
  rw [map_sum] at hu
  change g (U.subtype ⟨x,hx⟩) ∈ q.range
  rw [← hu,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,h]
  exact ⟨Finsupp.single i _,Finsupp.linearCombination_single _ _ _⟩

theorem extension_rank (A : Type) [Fintype A] (φ : K →+* L) (a : Regular K n) :
    tensorRank A (mapRingHom _ φ a) = tensorRank A a := by
  obtain ⟨q,hq⟩ := old_column (place A a).range φ (extendWord φ) (extend_smul φ)
  refine le_antisymm ?_ (extension_rank_le A φ a)
  have hl : (place A (mapRingHom _ φ a)).range ≤ q.range := by
    rintro _ ⟨x,rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact q.range.zero_mem
    | add u v hu hv => rw [map_add]; exact q.range.add_mem hu hv
    | single w r =>
      have he : Finsupp.single w r = r • basisWord L w := by
        rw [basisWord,Finsupp.smul_single,smul_eq_mul,mul_one]
      rw [he,map_smul,← extend_basis φ,← extend_place]
      exact q.range.smul_mem r (hq _ (LinearMap.mem_range_self _ _))
  exact (Submodule.finrank_mono hl).trans
    ((LinearMap.finrank_range_le q).trans (by
      rw [finrank_finsupp_self,Fintype.card_fin]
      exact le_rfl))

end Place

end LieProportions

end
end CommutingLifts
