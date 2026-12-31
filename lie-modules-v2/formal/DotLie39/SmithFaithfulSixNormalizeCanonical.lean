import DotLie39.SmithFaithfulSixNormalizeCounts

namespace DotLie39.SmithFaithfulSix
open scoped Classical BigOperators
noncomputable section

def sixCanonical (i:Fin 44) : ℕ := if i.val<38 then 1 else if i.val<42 then 2 else 6

theorem sixCanonical_values (i:Fin 44) : sixCanonical i=1∨sixCanonical i=2∨sixCanonical i=6 := by
  unfold sixCanonical
  split_ifs <;> simp

theorem sixCanonical_counts :
    sixCount sixCanonical (·=1)=38 ∧ sixCount sixCanonical (·=2)=4 ∧
      sixCount sixCanonical (·=3)=0 ∧ sixCount sixCanonical (·=6)=2 := by
  simp only [sixCount,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [sixCanonical]

theorem sixCount_zero_of_absent {I:Type} [Fintype I] (a:I→ℕ) (n:ℕ)
    (h:∀i,a i≠n) : sixCount a (·=n)=0 := by simp [sixCount,h]

/-- Equality of all coefficient counts produces a genuine reindexing. -/
theorem six_count_reindex {I J:Type} [Fintype I] [Fintype J] (a:I→ℕ) (b:J→ℕ)
    (h:∀n,sixCount a (·=n)=sixCount b (·=n)) :
    ∃ e:I≃J, ∀i,b (e i)=a i := by
  let e (n:ℕ) : {i:I//a i=n}≃{j:J//b j=n} := by
    letI := @Subtype.fintype I (fun i=>a i=n) (fun i=>Classical.propDecidable _) inferInstance
    letI := @Subtype.fintype J (fun j=>b j=n) (fun j=>Classical.propDecidable _) inferInstance
    apply Fintype.equivOfCardEq
    rw [←sixCount_eq_card a (·=n),←sixCount_eq_card b (·=n)]
    exact h n
  refine ⟨Equiv.ofFiberEquiv e,?_⟩
  intro i
  rw [Equiv.ofFiberEquiv_apply]
  exact ((e (a i)) ((Equiv.sigmaFiberEquiv a).symm i).snd).property

theorem six_reindex_equation {I J:Type} (a:I→ℕ) (b:J→ℕ)
    (e:I≃J) (h:∀i,b (e i)=a i) (x:I→ℤ) :
    LinearEquiv.funCongrLeft ℤ ℤ e.symm (sixDiagonal a x) =
      sixDiagonal b (LinearEquiv.funCongrLeft ℤ ℤ e.symm x) := by
  funext j
  change (a (e.symm j):ℤ)*x (e.symm j)=(b j:ℤ)*x (e.symm j)
  have H:=h (e.symm j)
  rw [e.apply_symm_apply] at H
  rw [H]

/-- Original unsorted positive factors, given only the rank and the
prime-divisibility counts, give genuine integral domain and range
coordinate changes to the fixed ordered Smith diagonal. -/
theorem six_normalize_canonical {I:Type} [Fintype I] [DecidableEq I] (a:I→ℕ)
    (ha:∀i,0<a i ∧ a i∣6)
    (hr:Fintype.card I=44)
    (h2:sixCount a (2∣·)=6)
    (h3:sixCount a (3∣·)=2) :
    ∃ L R:(I→ℤ)≃ₗ[ℤ](Fin 44→ℤ), ∀ x,
      L (sixDiagonal a x)=sixDiagonal sixCanonical (R x) := by
  have Hvalues (i:I) : a i=1∨a i=2∨a i=3∨a i=6 := by
    have H:=ha i
    have Hle:=Nat.le_of_dvd (by decide:0<6) H.2
    interval_cases a i <;> norm_num at *
  obtain ⟨b,hb,HB2,HB3,L,R,he⟩:=six_normalize_no_three a Hvalues (by omega)
  obtain ⟨HC,H2,H3⟩:=sixCount_identities b (fun i=>by
    rcases hb i with H|H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inr H)))
  have Hzero : sixCount b (·=3)=0 := sixCount_zero_of_absent b 3 (fun i=>by
    rcases hb i with H|H|H <;> omega)
  obtain ⟨K1,K2,K3,K6⟩:=sixCanonical_counts
  have Hall (n:ℕ) : sixCount b (·=n)=sixCount sixCanonical (·=n) := by
    by_cases H1:n=1
    · subst n;omega
    by_cases Hd:n=2
    · subst n;omega
    by_cases H6:n=6
    · subst n;omega
    rw [sixCount_zero_of_absent b n (fun i=>by rcases hb i with H|H|H <;> omega),
      sixCount_zero_of_absent sixCanonical n (fun i=>by
        rcases sixCanonical_values i with H|H|H <;> omega)]
  obtain ⟨e,hey⟩:=six_count_reindex b sixCanonical Hall
  let T:=LinearEquiv.funCongrLeft ℤ ℤ e.symm
  refine ⟨L.trans T,R.trans T,?_⟩
  intro x
  simp only [LinearEquiv.trans_apply]
  rw [he]
  exact six_reindex_equation b sixCanonical e hey _

end
end DotLie39.SmithFaithfulSix
