import LSRows

/-! Cancellation for a single label and the converse forced occurrence. -/
open Finset
noncomputable section
namespace LinearSums

variable {κ : Type*} {v w : Row κ}

def evalRow (v : Row κ) (x : Input v) (u : Input v) : ℝ :=
  ∑ i, u i * x i

def basis (v : Row κ) (i : Fin v.n) : Input v := fun j => if j=i then 1 else 0

theorem eval_basis (i : Fin v.n) (u : Input v) :
    evalRow v (basis v i) u = u i := by simp [evalRow,basis]

theorem eval_diff (x y : Input v) (a b : ℝ) (u : Input v) :
    evalRow v (fun i => a*x i - b*y i) u = a*evalRow v x u - b*evalRow v y u := by
  simp only [evalRow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem one_position (v : Row κ) (i : Fin v.n) :
    ∃ x : Input v, value v x = 1 := by
  refine ⟨fun j => if j=i then (v.a i)⁻¹ else 0,?_⟩
  simp [value, v.nz i]

theorem two_positions (u : Input v) (i j : Fin v.n)
    (h : v.a i * u j - v.a j * u i ≠ 0) :
    ∃ p : Input v, value v p = 1 ∧ evalRow v p u = 0 ∧
      ∀ l, l ≠ i → l ≠ j → p l = 0 := by
  let d := v.a i * u j - v.a j * u i
  refine ⟨fun l => (u j/d) * basis v i l - (u i/d) * basis v j l,?_,?_,?_⟩
  · change evalRow v _ v.a = 1
    rw [eval_diff, eval_basis,eval_basis]
    refine Eq.trans (b := d / d) ?_ (div_self h)
    unfold d
    ring
  · rw [eval_diff,eval_basis,eval_basis]
    ring
  · intro l hi hj
    simp [basis,hi,hj]

theorem cancel_or_multiple (u : Input v) (i : Fin v.n) :
    (∃ p : Input v, value v p = 1 ∧ evalRow v p u = 0) ∨
    (∃ c : ℝ, c ≠ 0 ∧ ∀ j, u j = c*v.a j) := by
  by_cases h : ∃ j, v.a i * u j - v.a j * u i ≠ 0
  · obtain ⟨j,hj⟩ := h
    obtain ⟨p,hp,he,_⟩ := two_positions u i j hj
    exact Or.inl ⟨p,hp,he⟩
  have hm : ∀ j, u j = u i / v.a i * v.a j := by
    intro j
    have hn : v.a i * u j - v.a j * u i = 0 :=
      by_contra (fun h' => h ⟨j,h'⟩)
    have hne := v.nz i
    field_simp
    linarith
  by_cases hn : u i = 0
  · obtain ⟨x,hx⟩ := one_position v i
    refine Or.inl ⟨x,hx,?_⟩
    apply sum_eq_zero
    intro j _
    rw [hm j,hn]
    simp
  · exact Or.inr ⟨_,div_ne_zero hn (v.nz i),hm⟩

theorem allocation_alternative (m : Assignment v w) (hc : matchesColor m)
    (i : Fin v.n) :
    (∃ p : Input v, value v p = 1 ∧ value w (pull m p) = 0) ∨
    ∃ e : Witness v w, e.slots = m := by
  rcases cancel_or_multiple (groupSum m) i with h|h
  · obtain ⟨p,hp,he⟩ := h
    exact Or.inl ⟨p,hp,by rw [by_groups]; exact he⟩
  · obtain ⟨c,hc',h⟩ := h
    exact Or.inr ⟨⟨m,hc,c,hc',(recover_iff m c).mpr h⟩,rfl⟩

theorem forced_read (e : Witness v w) (p : Input v) (h : value v p = 1) :
    value w (pull e.slots p) = e.scalar := by rw [e.recover,h,mul_one]

theorem uncancellable_iff (m : Assignment v w) (hc : matchesColor m) (i : Fin v.n) :
    (∀ p : Input v, value v p = 1 → value w (pull m p) ≠ 0) ↔
      ∃ e : Witness v w, e.slots = m := by
  constructor
  · intro h
    rcases allocation_alternative m hc i with hp|he
    · obtain ⟨p,hp,hz⟩ := hp
      exact (h p hp hz).elim
    · exact he
  · rintro ⟨e,rfl⟩ p hp
    rw [forced_read e p hp]
    exact e.nz

end LinearSums
