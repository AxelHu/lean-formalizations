import DotLie39.SmithFaithfulSixNormalizeZeros
import Mathlib.LinearAlgebra.FreeModule.PID

namespace DotLie39.SmithFaithfulSix
open Module
open scoped Classical
noncomputable section

/-- A chosen right inverse of the range restriction splits the domain
into its actual range and actual kernel. -/
def actualRangeKerEquiv {W:Type} [AddCommGroup W]
    (f:W→ₗ[ℤ]W) (s:f.range→ₗ[ℤ]W)
    (hs:f.rangeRestrict.comp s=LinearMap.id) :
    W≃ₗ[ℤ](f.range × f.ker) where
  toFun x := (f.rangeRestrict x, ⟨x-s (f.rangeRestrict x),by
    have H:=LinearMap.congr_fun hs (f.rangeRestrict x)
    change f.rangeRestrict (s (f.rangeRestrict x))=f.rangeRestrict x at H
    have E:=congrArg Subtype.val H
    change f (s (f.rangeRestrict x))=f x at E
    simp [LinearMap.mem_ker,E]⟩)
  invFun y := s y.1+y.2.val
  left_inv x := by simp
  right_inv y := by
    rcases y with ⟨y,z⟩
    have H:=LinearMap.congr_fun hs y
    change f.rangeRestrict (s y)=y at H
    have HZ:f.rangeRestrict z.val=0 := by
      apply Subtype.ext
      exact z.property
    have E:f.rangeRestrict (s y+z.val)=y := by simp [H,HZ]
    apply Prod.ext
    · exact E
    · apply Subtype.ext
      change s y+z.val-s (f.rangeRestrict (s y+z.val))=z.val
      rw [E]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add f.rangeRestrict x y
    · apply Subtype.ext
      change x+y-s (f.rangeRestrict (x+y)) =
        (x-s (f.rangeRestrict x))+(y-s (f.rangeRestrict y))
      rw [map_add,map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · exact map_smul f.rangeRestrict c x
    · apply Subtype.ext
      change c • x-s (f.rangeRestrict (c • x))=c • (x-s (f.rangeRestrict x))
      rw [map_smul,map_smul,smul_sub]

/-- Extend an actual embedding by its actual complement, with the
specified finite cardinal on the complementary part. -/
theorem basis_embedding_extend {I:Type} [Fintype I] {r:ℕ} (g:Fin r ↪ I) :
    ∃ e:(Fin r⊕Fin (Fintype.card I-r))≃I,
      (∀i,e (Sum.inl i)=g i) ∧ (∀j,e (Sum.inr j)∉Set.range g) := by
  let eg:=Equiv.ofInjective g g.injective
  let p:I→Prop:=fun i=>i∈Set.range g
  let : DecidablePred p := fun i=>Classical.propDecidable (p i)
  have H : Fintype.card {i:I//p i}=r := by
    change Fintype.card ↥(Set.range g)=r
    rw [←Fintype.card_congr eg,Fintype.card_fin]
  have Hc : Fintype.card {i:I//¬p i}=Fintype.card I-r := by
    rw [Fintype.card_subtype_compl p,H]
  let ec : Fin (Fintype.card I-r)≃{i:I//¬p i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Hc])
  let e:=(Equiv.sumCongr eg ec).trans (Equiv.sumCompl p)
  refine ⟨e,?_,?_⟩
  · intro i
    rfl
  · intro j
    exact (ec j).property

/-- Actual SmithNormalForm of a range induces the diagonalization
of the original endomorphism, with no additional assumption on f
or on its supplied (possibly unsorted) coefficients. -/
theorem actual_smith_range_diagonal {W I:Type} [AddCommGroup W] [Fintype I]
    {f:W→ₗ[ℤ]W} {r:ℕ} (t:Basis.SmithNormalForm f.range I r) :
    ∃ L R:W≃ₗ[ℤ](Fin r⊕Fin (Fintype.card I-r)→ℤ),
      ∀x,L (f x)=sixSignedDiagonalZeros (Fin (Fintype.card I-r))
        (Fin (Fintype.card I-r)) t.a (R x) := by
  let : Module.Free ℤ W := Module.Free.of_basis t.bM
  let : Module.Finite ℤ W := Module.Finite.of_basis t.bM
  let : Module.Free ℤ f.range := Module.Free.of_basis t.bN
  let : Module.Finite ℤ f.range := Module.Finite.of_basis t.bN
  obtain ⟨s,hs⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let E:=actualRangeKerEquiv f s hs
  have Hdim:=E.finrank_eq
  rw [Module.finrank_prod,Module.finrank_eq_card_basis t.bM,
    Module.finrank_eq_card_basis t.bN,Fintype.card_fin] at Hdim
  have Hker:finrank ℤ f.ker=Fintype.card I-r := by omega
  let B:= (Module.finBasis ℤ f.ker).reindex (finCongr Hker)
  let R:=E.trans ((t.bN.equivFun.prodCongr B.equivFun).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin (Fintype.card I-r)) ℤ ℤ).symm)
  obtain ⟨e,he,he'⟩:=basis_embedding_extend t.f
  let L:=t.bM.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ e)
  refine ⟨L,R,?_⟩
  intro x
  funext i
  cases i with
  | inl i =>
    change t.bM.repr (f x) (e (Sum.inl i)) =
      t.a i * t.bN.repr (f.rangeRestrict x) i
    rw [he]
    have H:=t.repr_apply_embedding_eq_repr_smul (f.rangeRestrict x) (i:=i)
    exact H.trans (by simp)
  | inr i =>
    change t.bM.repr (f x) (e (Sum.inr i))=0
    exact t.repr_eq_zero_of_notMem_range (f.rangeRestrict x) (he' i)

theorem actual_smith_range_diagonal_240 {W I:Type} [AddCommGroup W] [Fintype I]
    {f:W→ₗ[ℤ]W} (t:Basis.SmithNormalForm f.range I 44)
    (hI:Fintype.card I=240) :
    ∃ L R:W≃ₗ[ℤ](Fin 44⊕Fin 196→ℤ),
      ∀x,L (f x)=sixSignedDiagonalZeros (Fin 196) (Fin 196) t.a (R x) := by
  have H:=actual_smith_range_diagonal t
  rw [hI] at H
  exact H

end
end DotLie39.SmithFaithfulSix
