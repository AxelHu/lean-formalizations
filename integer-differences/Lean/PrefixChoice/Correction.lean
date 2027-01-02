module
public import PrefixChoice.Rules

/-!
# A power-of-two correction at lower exponential cost
-/

@[expose] public section
namespace PrefixChoice.Stencil

theorem first_rule : HasRule Unit 1 2 := by
  refine ⟨Bool,inferInstance,fun r => if r then 1 else -1,
    fun r _ => if r then 1 else 0,rfl,?_,?_⟩
  · rintro (_|_) _ <;> norm_num
  intro v e
  simp

theorem pair_rule : HasRule Bool 2 3 := by
  let c : Bool ⊕ Unit → ℤ := Sum.elim (fun _ => 1) (fun _ => -2)
  let x : Bool ⊕ Unit → ℤ := Sum.elim (fun b => if b then 2 else 0) (fun _ => 1)
  refine ⟨Bool ⊕ Unit,inferInstance,c,fun r _ => x r,by simp,?_,?_⟩
  · rintro ((_ | _) | _) _ <;> norm_num [x]
  intro v e
  rw [Fintype.sum_sum_type]
  simp [x,c]
  ring

theorem odd_correction (k : ℕ) (I : Type) [Fintype I]
    (h : Fintype.card I = 2*k+1) : HasRule I (2^k) (2 * 3^k) := by
  induction k generalizing I with
  | zero =>
    simpa using first_rule.relabel (J := I) (by simp [h])
  | succ k ih =>
    let J := Fin (2*k+1)
    have A := ih J (by simp [J])
    have h' : Fintype.card (Bool ⊕ J) = Fintype.card I := by
      rw [Fintype.card_sum,Fintype.card_bool,h,show Fintype.card J = 2*k+1 by simp [J]]
      omega
    have B := (pair_rule.tensor A).relabel h'
    rwa [show (2 : ℤ)^(k+1) = 2 * 2^k by ring,
      show 2 * 3^(k+1) = 3 * (2 * 3^k) by ring]

theorem double_rule {I : Type} [Fintype I] {u : ℤ} {n k : ℕ}
    (hu : Odd u) (hk : 0 < k) (h : Fintype.card I = 2*k+1)
    (A : HasRule I (2*u) n) : HasRule I 2 (n + 2 * 3^k) := by
  obtain ⟨a,b,he⟩ := cancel_double hu hk
  exact he ▸ A.combine (odd_correction k I h) a b

end PrefixChoice.Stencil
