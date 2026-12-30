import GridSchedule

/-!
A single clock schedule works for many test lengths. The label on
the other array for a test is any prefix long enough for every
individual comparison in that test interval.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset PadicOverlap PadicOverlap.Law DiagonalDimension Block

variable (h : Grid) (cut : ℕ → ℕ)

theorem telescope (p : Positive h) {a b j : ℕ} (ab : a ≤ b)
    (room : ∀ i ∈ Ico a b, cut i ≤ j) :
    h b j - h a j ≤ bill h cut a b := by
  rw [← sum_Ico_sub (fun i => h i j) ab]
  exact sum_le_sum fun i hi => p.decreasing i (room i hi)

theorem interval {a L N b : ℕ} {q : ℝ}
    (p : Positive h) (nn : ∀ i j, 0 ≤ dx h i j)
    (fits : a + N * L ≤ b) (gap : bill h cut a b < (N : ℝ) * q)
    (label : ℕ → ℕ)
    (room : ∀ n < N, ∀ i ∈ Ico (a+n*L) (a+(n+1)*L), cut i ≤ label n) :
    ∃ n < N, h (a+(n+1)*L) (label n) - h (a+n*L) (label n) < q := by
  have base : ∀ n : ℕ, a+n*L ≤ a+(n+1)*L := by
    intro n
    rw [Nat.succ_mul]
    omega
  by_contra! fail
  have recur : ∀ n ≤ N, (n:ℝ)*q ≤ bill h cut a (a+n*L) := by
    intro n
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      intro hn
      have short := telescope h cut p (base n) (room n hn)
      have add := add_le_add (ih (Nat.le_of_succ_le hn)) ((fail n hn).trans short)
      unfold bill at add
      rw [sum_Ico_consecutive _ (Nat.le_add_right _ _) (base n)] at add
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add
  have sub : Ico a (a+N*L) ⊆ Ico a b :=
    fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le fits⟩
  exact gap.not_ge ((recur N le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => nn i _))

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)
  (x : ℕ → Ω → X) (y : ℕ → Ω → Y)

theorem prefix_step {a b j : ℕ} (ab : a ≤ b) :
    entropy μ key x y b j - entropy μ key x y a j =
      CE μ (pair key x y a j) (records x b) := by
  have sub : ∀ r l, records x b r = records x b l → records x a r = records x a l := by
    induction b, ab using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ b _ ih =>
      intro r l eq
      exact ih r l (List.cons.inj eq).2
  unfold entropy CE
  congr 1
  apply μ.H_congr
  intro r l
  simp only [finer,pair,Prod.mk.injEq]
  exact ⟨fun v => ⟨⟨⟨v.1.1,sub r l v.1.2⟩,v.2⟩,v.1.2⟩,
    fun v => ⟨⟨v.1.1.1,v.2⟩,v.1.2⟩⟩

theorem window {a L N b : ℕ} {q : ℝ}
    (fits : a + N * L ≤ b) (gap : bill (entropy μ key x y) cut a b < (N : ℝ) * q)
    (label : ℕ → ℕ)
    (room : ∀ n < N, ∀ i ∈ Ico (a+n*L) (a+(n+1)*L), cut i ≤ label n) :
    ∃ n < N, CE μ (pair key x y (a+n*L) (label n)) (records x (a+(n+1)*L)) < q := by
  obtain ⟨n,hn,small⟩ := interval _ cut (valid μ key x y) (nonneg μ key x y) fits gap label room
  exact ⟨n,hn,by rw [← prefix_step μ key x y (by rw [Nat.succ_mul]; omega)]; exact small⟩

end FlagRecovery.Lag
