import DotLie39.SmithFaithfulSixNormalize

namespace DotLie39.SmithFaithfulSix
open scoped Classical BigOperators
noncomputable section

def sixCount {I:Type} [Fintype I] (a:I→ℕ) (p:ℕ→Prop) : ℕ :=
  ∑i, if p (a i) then 1 else 0

theorem sixCount_eq_card {I:Type} [Fintype I] (a:I→ℕ) (p:ℕ→Prop) :
    sixCount a p = Fintype.card {i:I//p (a i)} := by
  rw [Fintype.card_subtype,Finset.card_filter]
  rfl

theorem sixCount_replace {I:Type} [Fintype I] [DecidableEq I] (a:I→ℕ) (u v:I)
    (h:u≠v) (hu:a u=2) (hv:a v=3) (p:ℕ→Prop) :
    sixCount (pairReplace a u v) p + (if p 2 then 1 else 0) + (if p 3 then 1 else 0) =
      sixCount a p + (if p 1 then 1 else 0) + (if p 6 then 1 else 0) := by
  let S : Finset I := Finset.univ.erase u |>.erase v
  have split (b:I→ℕ) :
      sixCount b p = (∑i∈S, if p (b i) then 1 else 0) +
        (if p (b v) then 1 else 0) + (if p (b u) then 1 else 0) := by
    unfold sixCount S
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ v⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  have HE : (∑i∈S, if p (pairReplace a u v i) then 1 else 0) =
      ∑i∈S, if p (a i) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true] at hi
    simp [pairReplace,hi.1,hi.2]
  rw [split (pairReplace a u v),split a,HE]
  simp [pairReplace,h.symm,hu,hv]
  omega

theorem sixCount_identities {I:Type} [Fintype I] (a:I→ℕ)
    (ha:∀i,a i=1∨a i=2∨a i=3∨a i=6) :
    Fintype.card I = sixCount a (·=1)+sixCount a (·=2)+sixCount a (·=3)+sixCount a (·=6) ∧
    sixCount a (2∣·)=sixCount a (·=2)+sixCount a (·=6) ∧
    sixCount a (3∣·)=sixCount a (·=3)+sixCount a (·=6) := by
  constructor
  · unfold sixCount
    simp only [←Finset.sum_add_distrib]
    have HC : Fintype.card I = ∑ _i:I, (1:ℕ) := by simp
    rw [HC]
    apply Finset.sum_congr rfl
    intro i _
    rcases ha i with H|H|H|H <;> simp [H]
  constructor <;> unfold sixCount <;> rw [←Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> rcases ha i with H|H|H|H <;> norm_num [H]

theorem sixCount_pos_exists {I:Type} [Fintype I] (a:I→ℕ) (n:ℕ)
    (h:0<sixCount a (·=n)) : ∃i,a i=n := by
  by_contra H
  push Not at H
  simp [sixCount,H] at h

/-- Simultaneously complete all opposite 2/3 pairs using actual
unimodular transformations. Counts of both prime divisibilities
are preserved at each step. -/
theorem six_normalize_no_three {I:Type} [Fintype I] [DecidableEq I] (a:I→ℕ)
    (ha:∀i,a i=1∨a i=2∨a i=3∨a i=6)
    (h2:sixCount a (3∣·)≤sixCount a (2∣·)) :
    ∃ b:I→ℕ, (∀i,b i=1∨b i=2∨b i=6) ∧
      sixCount b (2∣·)=sixCount a (2∣·) ∧ sixCount b (3∣·)=sixCount a (3∣·) ∧
      ∃ L R:(I→ℤ)≃ₗ[ℤ](I→ℤ), ∀ x, L (sixDiagonal a x)=sixDiagonal b (R x) := by
  generalize hn:sixCount a (·=3)=n
  induction n generalizing a with
  | zero =>
    refine ⟨a,?_,rfl,rfl,LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _=>rfl⟩
    intro i
    rcases ha i with H|H|H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · have Hpos:sixCount a (·=3)>0 := by
        unfold sixCount
        have H1:=Finset.single_le_sum (f:=fun j=>@ite ℕ (a j=3) (Classical.propDecidable _) 1 0)
          (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
        simp only [H,ite_true] at H1
        exact H1
      rw [hn] at Hpos
      omega
    · exact Or.inr (Or.inr H)
  | succ n ih =>
    obtain ⟨_,H2,H3⟩:=sixCount_identities a ha
    obtain ⟨u,hu⟩:=sixCount_pos_exists a 2 (by omega)
    obtain ⟨v,hv⟩:=sixCount_pos_exists a 3 (by omega)
    have huv:u≠v := by intro H; rw [H,hv] at hu;omega
    let c:=pairReplace a u v
    have hc:∀i,c i=1∨c i=2∨c i=3∨c i=6 := by
      intro i
      by_cases H:i=u
      · simp [c,pairReplace,H]
      by_cases H':i=v
      · subst i; simp [c,pairReplace,huv.symm]
      exact (by simpa [c,pairReplace,H,H'] using ha i)
    have E2:=sixCount_replace a u v huv hu hv (2∣·)
    have E3:=sixCount_replace a u v huv hu hv (3∣·)
    have En:=sixCount_replace a u v huv hu hv (·=3)
    norm_num at E2 E3 En
    change sixCount c (2∣·)=sixCount a (2∣·) at E2
    change sixCount c (3∣·)=sixCount a (3∣·) at E3
    change sixCount c (·=3)+1=sixCount a (·=3) at En
    obtain ⟨b,hb,hb2,hb3,L,R,he⟩:=ih c hc (by omega) (by omega)
    refine ⟨b,hb,by omega,by omega,(pairLeft u v huv).trans L,(pairRight u v huv).trans R,?_⟩
    intro x
    simp only [LinearEquiv.trans_apply]
    rw [pair_replace_equation a u v huv hu hv]
    exact he _

end
end DotLie39.SmithFaithfulSix
