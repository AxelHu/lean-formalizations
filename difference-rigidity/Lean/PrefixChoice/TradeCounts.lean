module
public import PrefixChoice.TradeReturn

/-!
# A common root with precisely the same feasible words
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {T D : Board U} {s t z : ℤ} {a b w : RouteWord U}

variable {P Q : Finset ℤ}

def freq (T : Board U) (P : Finset ℤ) (w : RouteWord U) :=
  #(P.filter fun z => can T z w)

def agrees (T D : Board U) (P Q : Finset ℤ) :=
  ∀ w, freq T P w = freq D Q w

theorem freq_nil (hp : P ⊆ T.places) : freq T P [] = #P := by
  unfold freq
  exact congrArg card (filter_true_of_mem fun _ hx => hp hx)

theorem freq_yes (T : Board U) (P : Finset ℤ) (w a : RouteWord U) :
    freq T (P.filter (fun z => can T z w)) a = freq T P (both w a) := by
  simp only [freq,filter_filter,both_iff]

theorem freq_no (T : Board U) (P : Finset ℤ) (w a : RouteWord U) :
    freq T (P.filter (fun z => ¬can T z w)) a = freq T P a - freq T P (both w a) := by
  have h := card_filter_add_card_filter_not (s := P.filter fun z => can T z a)
    (fun z => can T z w)
  simp only [freq,filter_filter,both_iff] at *
  suffices hx : #(P.filter fun z => can T z w ∧ can T z a) +
      #(P.filter fun z => ¬can T z w ∧ can T z a) = #(P.filter fun z => can T z a) by
    exact (Nat.sub_eq_of_eq_add' hx.symm).symm
  refine Eq.trans ?_ h
  congr 2 <;> ext <;> simp [and_comm]

theorem agrees.cards (h : agrees T D P Q) (hp : P ⊆ T.places) (hq : Q ⊆ D.places) :
    #P = #Q := by
  rw [← freq_nil hp,← freq_nil hq,h]

theorem matched (hp : P ⊆ T.places) (hq : Q ⊆ D.places)
    (he : agrees T D P Q) (hs : s ∈ P) : ∃ t ∈ Q, same T D s t := by
  suffices hh : ∀ k : ℕ, #Q ≤ k → ∃ t ∈ Q, same T D s t from hh _ le_rfl
  intro k
  induction k generalizing P Q with
  | zero =>
    have h := card_pos.mpr (show P.Nonempty from ⟨s,hs⟩)
    have hc := he.cards hp hq
    omega
  | succ k ih =>
    intro hn
    obtain ⟨u,hu⟩ := card_pos.mp ((he.cards hp hq) ▸
      (card_pos.mpr (show P.Nonempty from ⟨s,hs⟩)) : 0 < #Q)
    by_cases hh : same T D s u
    · exact ⟨u,hu,hh⟩
    unfold same at hh
    obtain ⟨w,hw⟩ := not_forall.mp hh
    by_cases hy : can T s w
    · have hm : ¬can D u w := fun hm => hw (iff_of_true hy hm)
      have hb := card_lt_card (show Q.filter (fun z => can D z w) ⊂ Q from
        ⟨filter_subset _ _,fun he => hm (mem_filter.mp (he hu)).2⟩)
      obtain ⟨t,ht,ht'⟩ := ih (P := P.filter fun z => can T z w)
        (Q := Q.filter fun z => can D z w)
        ((filter_subset _ _).trans hp) ((filter_subset _ _).trans hq)
        (fun a => by rw [freq_yes,freq_yes,he]) (mem_filter.mpr ⟨hs,hy⟩) (by omega)
      exact ⟨t,(mem_filter.mp ht).1,ht'⟩
    have hm : can D u w := by_contra fun h => hw (iff_of_false hy h)
    have hb := card_lt_card (show Q.filter (fun z => ¬can D z w) ⊂ Q from
      ⟨filter_subset _ _,fun he => (mem_filter.mp (he hu)).2 hm⟩)
    obtain ⟨t,ht,ht'⟩ := ih (P := P.filter fun z => ¬can T z w)
      (Q := Q.filter fun z => ¬can D z w)
      ((filter_subset _ _).trans hp) ((filter_subset _ _).trans hq)
      (fun a => by rw [freq_no,freq_no,he,he]) (mem_filter.mpr ⟨hs,hy⟩) (by omega)
    exact ⟨t,(mem_filter.mp ht).1,ht'⟩

end Route

end PrefixChoice.Trade
