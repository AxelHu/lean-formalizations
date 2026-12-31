import CommutingLifts.LieVerticesSmallCopies
import CommutingLifts.LieVerticesSmallRegularVertex

namespace DotLie39
open CommutingLifts
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open CommutingLifts.LieVertices.Actual
open CommutingLifts.LieVertices.Flags.Partition
open scoped Classical

/-- Actual representatives and occurrence layers of a given
decomposition at prime-power degree. No representatives or
completeness are supplied as assumptions. -/
structure PrimePowerLayers (K:Type) [Field K] {p d:ℕ}
    [Fact p.Prime] [CharP K p] {ι:Type}[Fintype ι]
    (D:Parts K (Sn (p^d)) (lie K (p^d)) ι) where
  Q : Fin d → Subgroup (Sn (p^d))
  order : ∀i,Nat.card (Q i)=p^(d-i.val)
  supported : ∀i,Supported (Q i) (Letter (p^d)) p
  index : ∀i,Nat.card (Index (Q i) (Letter (p^d)))=p^i.val
  covers : Small.Representatives.Covers D Q p
  nonbot : ∀i,Q i≠⊥
  order_injective : Function.Injective (fun i=>Nat.card (Q i))
  occurrences : (Σ i:Fin d,D.Occurs (Q i)) ≃ Small.Selected.Nonprojects D
  regular_once : ∀i,p^i.val=1→Fintype.card (D.Occurs (Q i))=1
  thin_empty : ∀i,p^i.val≤4→p∣p^i.val→IsEmpty (D.Occurs (Q i))
  total : Fintype.card (Small.Selected.Nonprojects D)=∑ i,Fintype.card (D.Occurs (Q i))

/-- The actual positive-rank layers for every prime-power degree.
The case d=0 is permitted: the family is empty. -/
noncomputable def primePowerLayers (K:Type)[Field K]{p d:ℕ}
    [Fact p.Prime][CharP K p]{ι:Type}[Fintype ι]
    (D:Parts K (Sn (p^d)) (lie K (p^d)) ι):PrimePowerLayers K D:=by
  classical
  have hp:p.Prime:=Fact.out
  have hQ:∀i:Fin d,∃Q:Subgroup (Sn (p^d)),
      Supported Q (Letter (p^d)) p ∧ Nat.card Q=p^(d-i.val):=by
    intro i
    apply Small.FreeAction.free_copies (d:=d-i.val) (m:=p^i.val)
      (pow_pos hp.pos _)
    rw [←pow_add,Nat.sub_add_cancel i.isLt.le]
  choose Q hs ho using hQ
  have hidx:∀i:Fin d,Nat.card (Index (Q i) (Letter (p^d)))=p^i.val:=by
    intro i
    have H:=Small.FreeAction.orbit_product (hs i)
    rw [ho i] at H
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (d-i.val))
    rw [H,←pow_add,Nat.sub_add_cancel i.isLt.le]
  have HC:Small.Representatives.Covers D Q p:=
    Small.actual_coverage D (m:=1) (by decide) hp.not_dvd_one (by simp) Q ho hs
  obtain ⟨hne,hi⟩:=Small.orders Q hp ho
  let _finiteLie:FiniteDimensional K (lie K (p^d)):=lie_finite K (p^d)
  let E: (Σ i:Fin d,D.Occurs (Q i)) ≃ Small.Selected.Nonprojects D:=
    Small.Representatives.occurrences D Q hne p hi HC
  refine {
    Q := Q
    order := ho
    supported := hs
    index := hidx
    covers := HC
    nonbot := hne
    order_injective := hi
    occurrences := E
    regular_once := ?_
    thin_empty := ?_
    total := ?_ }
  · intro i ht
    apply Small.Bounds.regular_once D (hs i)
    have H:=Small.FreeAction.orbit_product (hs i)
    rw [hidx i,ht,mul_one] at H
    exact H
  · intro i ht hdvd
    have grp:IsPGroup p (Q i):=fun g=>⟨1,by rw [pow_one,(hs i).2.1]⟩
    exact Small.Bounds.thin_empty D grp (pow_pos hp.pos _) (hs i) (hidx i) ht hdvd
  · rw [←Fintype.card_congr E,Fintype.card_sigma]

end DotLie39
