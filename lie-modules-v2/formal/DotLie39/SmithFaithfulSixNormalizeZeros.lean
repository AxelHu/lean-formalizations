import DotLie39.SmithFaithfulSixNormalizeCanonical

namespace DotLie39.SmithFaithfulSix
open scoped Classical
noncomputable section

/-- A rectangular diagonal: nonzero coordinates in I; the two zero
complements may have different sizes. -/
def sixDiagonalZeros {I:Type} (J K:Type) (a:I→ℕ) :
    (I⊕J→ℤ)→ₗ[ℤ](I⊕K→ℤ) where
  toFun x := Sum.elim (fun i => (a i:ℤ)*x (Sum.inl i)) (fun _=>0)
  map_add' x y := by ext i; cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    cases i with
    | inl i => simp; ring
    | inr i => simp

theorem six_zero_extension {I I' J K:Type} (a:I→ℕ) (b:I'→ℕ)
    (L R:(I→ℤ)≃ₗ[ℤ](I'→ℤ))
    (h:∀x,L (sixDiagonal a x)=sixDiagonal b (R x)) :
    ∃ L' : (I⊕K→ℤ)≃ₗ[ℤ](I'⊕K→ℤ),
    ∃ R' : (I⊕J→ℤ)≃ₗ[ℤ](I'⊕J→ℤ),
      ∀x,L' (sixDiagonalZeros J K a x)=sixDiagonalZeros J K b (R' x) := by
  let L' := (LinearEquiv.sumArrowLequivProdArrow I K ℤ ℤ).trans
    ((L.prodCongr (LinearEquiv.refl ℤ (K→ℤ))).trans
      (LinearEquiv.sumArrowLequivProdArrow I' K ℤ ℤ).symm)
  let R' := (LinearEquiv.sumArrowLequivProdArrow I J ℤ ℤ).trans
    ((R.prodCongr (LinearEquiv.refl ℤ (J→ℤ))).trans
      (LinearEquiv.sumArrowLequivProdArrow I' J ℤ ℤ).symm)
  refine ⟨L',R',?_⟩
  intro x
  funext i
  cases i with
  | inl i =>
    change L (fun j => (a j:ℤ)*x (Sum.inl j)) i =
      (b i:ℤ)*R (fun j => x (Sum.inl j)) i
    exact congrFun (h (fun j=>x (Sum.inl j))) i
  | inr i => rfl

theorem six_normalize_canonical_zeros {I:Type} [Fintype I] [DecidableEq I]
    (J K:Type) (a:I→ℕ)
    (ha:∀i,0<a i ∧ a i∣6) (hr:Fintype.card I=44)
    (h2:sixCount a (2∣·)=6) (h3:sixCount a (3∣·)=2) :
    ∃ L : (I⊕K→ℤ)≃ₗ[ℤ](Fin 44⊕K→ℤ),
    ∃ R : (I⊕J→ℤ)≃ₗ[ℤ](Fin 44⊕J→ℤ),
      ∀x,L (sixDiagonalZeros J K a x)=sixDiagonalZeros J K sixCanonical (R x) := by
  obtain ⟨L,R,H⟩:=six_normalize_canonical a ha hr h2 h3
  exact six_zero_extension a sixCanonical L R H

/-- Coordinate sign normalization is itself a genuine integral involution. -/
def sixSignChange {I:Type} (a:I→ℤ) : (I→ℤ)≃ₗ[ℤ](I→ℤ) where
  toFun x i := if a i<0 then -x i else x i
  invFun x i := if a i<0 then -x i else x i
  left_inv x := by funext i; by_cases H:a i<0 <;> simp [H]
  right_inv x := by funext i; by_cases H:a i<0 <;> simp [H]
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,RingHom.id_apply]; split_ifs <;> ring

theorem six_signed_abs_equation {I:Type} (a:I→ℤ) (x:I→ℤ) :
    (fun i=>a i*x i)=sixDiagonal (fun i=>(a i).natAbs) (sixSignChange a x) := by
  funext i
  change a i*x i=((a i).natAbs:ℤ)*(if a i<0 then -x i else x i)
  split_ifs with h
  · have H : 0≤-a i := by omega
    have HH:=Int.natAbs_of_nonneg H
    rw [Int.natAbs_neg] at HH
    rw [HH]
    ring
  · rw [Int.natAbs_of_nonneg (by omega)]

/-- A signed input diagonal and its unchanged zero complement. -/
def sixSignedDiagonalZeros {I:Type} (J K:Type) (a:I→ℤ) :
    (I⊕J→ℤ)→ₗ[ℤ](I⊕K→ℤ) where
  toFun x := Sum.elim (fun i=>a i*x (Sum.inl i)) (fun _=>0)
  map_add' x y := by ext i; cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    cases i with
    | inl i => simp; ring
    | inr i => simp

def sixSignChangeZeros {I:Type} (J:Type) (a:I→ℤ) :
    (I⊕J→ℤ)≃ₗ[ℤ](I⊕J→ℤ) :=
  (LinearEquiv.sumArrowLequivProdArrow I J ℤ ℤ).trans
    (((sixSignChange a).prodCongr (LinearEquiv.refl ℤ (J→ℤ))).trans
      (LinearEquiv.sumArrowLequivProdArrow I J ℤ ℤ).symm)

theorem six_signed_zero_equation {I J K:Type} (a:I→ℤ) (x:I⊕J→ℤ) :
    sixSignedDiagonalZeros J K a x =
      sixDiagonalZeros J K (fun i=>(a i).natAbs) (sixSignChangeZeros J a x) := by
  funext i
  cases i with
  | inl i =>
    exact congrFun (six_signed_abs_equation a (fun j=>x (Sum.inl j))) i
  | inr i => rfl

theorem six_normalize_canonical_signed_zeros {I:Type} [Fintype I] [DecidableEq I]
    (J K:Type) (a:I→ℤ)
    (ha:∀i,0<(a i).natAbs ∧ (a i).natAbs∣6) (hr:Fintype.card I=44)
    (h2:sixCount (fun i=>(a i).natAbs) (2∣·)=6)
    (h3:sixCount (fun i=>(a i).natAbs) (3∣·)=2) :
    ∃ L : (I⊕K→ℤ)≃ₗ[ℤ](Fin 44⊕K→ℤ),
    ∃ R : (I⊕J→ℤ)≃ₗ[ℤ](Fin 44⊕J→ℤ),
      ∀x,L (sixSignedDiagonalZeros J K a x)=sixDiagonalZeros J K sixCanonical (R x) := by
  obtain ⟨L,R,H⟩:=six_normalize_canonical_zeros J K (fun i=>(a i).natAbs) ha hr h2 h3
  refine ⟨L,(sixSignChangeZeros J a).trans R,?_⟩
  intro x
  rw [six_signed_zero_equation]
  exact H _

/-- Flatten the normalized nonzero block followed by an arbitrary finite
zero block to its literal ordered rectangular diagonal. -/
def sixCanonicalFull {n:ℕ} (i:Fin (44+n)) : ℕ :=
  if i.val<38 then 1 else if i.val<42 then 2 else if i.val<44 then 6 else 0

def sixFlatten (n:ℕ) : (Fin 44⊕Fin n→ℤ)≃ₗ[ℤ](Fin (44+n)→ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ finSumFinEquiv.symm

theorem six_flatten_equation (n:ℕ) (x:Fin 44⊕Fin n→ℤ) :
    sixFlatten n (sixDiagonalZeros (Fin n) (Fin n) sixCanonical x) =
      sixDiagonal (sixCanonicalFull (n:=n)) (sixFlatten n x) := by
  funext i
  obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective i
  change sixDiagonalZeros (Fin n) (Fin n) sixCanonical x
      (finSumFinEquiv.symm (finSumFinEquiv j)) =
    (sixCanonicalFull (finSumFinEquiv j):ℤ)*x (finSumFinEquiv.symm (finSumFinEquiv j))
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left]
    change (sixCanonical j:ℤ)*x (Sum.inl j)=(sixCanonicalFull (Fin.castAdd n j):ℤ)*x (Sum.inl j)
    simp [sixCanonicalFull,sixCanonical,j.isLt]
  | inr j =>
    rw [finSumFinEquiv_apply_right]
    have H1 : ¬(44+j.val<38) := by omega
    have H2 : ¬(44+j.val<42) := by omega
    have H3 : ¬(44+j.val<44) := by omega
    change 0=(sixCanonicalFull (Fin.natAdd 44 j):ℤ)*x (Sum.inr j)
    simp [sixCanonicalFull,H1,H2,H3]

theorem six_normalize_canonical_signed_fin240 {I:Type} [Fintype I] [DecidableEq I]
    (a:I→ℤ)
    (ha:∀i,0<(a i).natAbs ∧ (a i).natAbs∣6) (hr:Fintype.card I=44)
    (h2:sixCount (fun i=>(a i).natAbs) (2∣·)=6)
    (h3:sixCount (fun i=>(a i).natAbs) (3∣·)=2) :
    ∃ L R : (I⊕Fin 196→ℤ)≃ₗ[ℤ](Fin 240→ℤ),
      ∀x,L (sixSignedDiagonalZeros (Fin 196) (Fin 196) a x)=
        sixDiagonal (sixCanonicalFull (n:=196)) (R x) := by
  obtain ⟨L,R,H⟩:=six_normalize_canonical_signed_zeros (Fin 196) (Fin 196) a ha hr h2 h3
  refine ⟨L.trans (sixFlatten 196),R.trans (sixFlatten 196),?_⟩
  intro x
  simp only [LinearEquiv.trans_apply]
  rw [H]
  exact six_flatten_equation 196 _

end
end DotLie39.SmithFaithfulSix
