module
public import PrefixChoice.PaneRepaint

/-!
# Finite amplification and one common index set of columns
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {V : Type} {q b k u a : ℕ}

/-- At least two-to-one amplification in a short block. -/
theorem amplify (hp : 0 < k) (he : a ≤ b*k) : 2*a^k ≤ (a+b)^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hx (j : ℕ) : a^(j+1) + b*(j+1)*a^j ≤ (a+b)^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := Nat.mul_le_mul_right a ih
      have h2 := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_right a b) (j+1))
      calc
        _ = (a^(j+1)+b*(j+1)*a^j)*a + a^(j+1)*b := by
          rw [pow_succ _ (j+1),Nat.mul_add b (j+1),mul_one,add_mul,add_mul,
            Nat.mul_assoc (b*(j+1)),← pow_succ a j,Nat.mul_comm b (a^(j+1)),← Nat.add_assoc]
        _ ≤ (a+b)^(j+1)*a + (a+b)^(j+1)*b := Nat.add_le_add h1 h2
        _ = _ := by rw [← mul_add,← pow_succ]
  have hh : a^n.succ ≤ b*n.succ*a^n := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ he
  rw [two_mul]
  exact (Nat.add_le_add_left hh _).trans (hx n)

def toll (p k b : ℕ) := p ^ k * (6*b*k+1)

theorem suppress (ha : 0 < a+b) (hp : 0 < k) (he : a ≤ b*k)
    (hu : 0 < u) {J c : ℕ} (hc : J < 2^c) :
    J^u * a^(k*c*u) < (a+b)^(k*c*u) := by
  have h1 : J * a^(k*c) < (a+b)^(k*c) := by
    by_cases hz : 0 < a
    · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hz))
      have h2 := Nat.pow_le_pow_left (amplify hp he) c
      rwa [mul_pow,← pow_mul,← pow_mul] at h2
    have hc' : 0 < c ∨ J = 0 := by
      rcases Nat.eq_zero_or_pos c with h|h
      · rw [h,pow_zero] at hc
        omega
      exact .inl h
    rcases hc' with h|h
    · have h0 : a^(k*c) = 0 := by rw [Nat.eq_zero_of_not_pos hz,zero_pow (Nat.mul_pos hp h).ne']
      rw [h0,mul_zero]
      exact Nat.pow_pos ha
    rw [h,zero_mul]
    exact Nat.pow_pos ha
  have h2 := Nat.pow_lt_pow_left h1 hu.ne'
  rwa [mul_pow,← pow_mul,← pow_mul] at h2

variable [Fintype V] [Fintype α] {A : Finset α} {S : Finset V}

noncomputable def missAll (H : α → X → Prop) (S : Finset V) (m : ℕ) :=
  (univ : Finset (Fin m → V → α)).filter fun f => ∀ i, Visible H (S.image (f i))

theorem miss_bound (H : α → X → Prop) (S : Finset V) (m : ℕ) :
    #(missAll H S m) ≤ #(missed H S)^m := by
  let U := missAll H S m
  let lab (x : U) (i : Fin m) : missed H S :=
    ⟨x.val i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2 i⟩⟩
  have he : Function.Injective lab := by
    intro x y he
    exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun he i)))
  have hh := Fintype.card_le_of_injective lab he
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hh

theorem inexpensive (hq : 0 < Fintype.card α) (hu : 0 < u)
    (hA : ¬Visible H A) (hs : #S = #A) (hv : Fintype.card V ≤ 2^(6*b*u)) :
    Fintype.card V ^ #A * #(missAll H S (toll (Fintype.card α) #A b * u)) <
      Fintype.card (Fin (toll (Fintype.card α) #A b * u) → V → α) := by
  let J := 2^(6*b*#A)
  have hv' : Fintype.card V ^ #A ≤ J ^ u := by
    refine (Nat.pow_le_pow_left hv #A).trans ?_
    unfold J
    rw [← pow_mul,← pow_mul,Nat.mul_right_comm]
  have ha : 0 < #(missed H S)+#(struck H S) := by
    rw [cases_column,Fintype.card_fun]
    exact Nat.pow_pos hq
  have hi := suppress ha (Nat.pow_pos hq) (repaint hA hs) hu
    (J := J) (c := 6*b*#A+1) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [cases_column] at hi
  rw [Fintype.card_fun,Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.mul_le_mul hv' (miss_bound _ _ _)) hi

end PrefixChoice.Window.Game
