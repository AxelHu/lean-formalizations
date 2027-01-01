module
public import RowWindows.Sparsity

/-!
# Quiet prefixes in every genuinely composite address

A reset is obtained inside the *original* word, before any replacements.
The length inequality also accounts for the visible part of the retained
atom, which is the input for the separate packing estimate.
-/

@[expose] public section
namespace RowWindows
open List

variable {α : Type*} {e : α} {A : List α → Prop}
  {D : ℕ → ℕ → Prop}

def ElementaryPrefix (e : α) (A : List α → Prop) (w : List α) : Prop :=
  ∃ W v a, A W ∧ v <:+: W ∧ w <+: replicate a e ++ v

section
variable [DecidableEq α]

theorem Reduced.big {M k t : ℕ} {w : List α}
    (h : Reduced e A D k M w) (hm : w.length + slack k + k*t < k * cost e w) :
    ∃ p v s W, A W ∧ v <:+: W ∧ t < v.length ∧ w = p ++ v ++ s ∧
      k * (cost e p + cost e s) ≤ w.length + slack k ∧ Witness e D W.length p := by
  rcases h with h | ⟨p,v,s,W,hw,_,hv,rfl,hc,ht⟩
  · omega
  refine ⟨p,v,s,W,hw,hv,?_,rfl,hc,ht⟩
  have eq : cost e (p ++ v ++ s) = cost e p + cost e s + cost e v := by
    rw [cost_append, cost_append]
    omega
  rw [eq, Nat.mul_add] at hm
  by_contra hall
  have le : cost e v ≤ t := (cost_le _ _).trans (Nat.le_of_not_gt hall)
  have := Nat.mul_le_mul_left k le
  omega

theorem Reduced.forced_gap {M k t r : ℕ} {w : List α}
    (h : Reduced e A D k M w) (hm : w.length + slack k + k*t < k * cost e w)
    (hr : r ≤ t) (hw : ¬ElementaryPrefix e A (w.take r)) :
    ∃ a x g b v s W, A W ∧ v <:+: W ∧ t < v.length ∧
      w = replicate a e ++ x ++ replicate g e ++ b ++ v ++ s ∧
      k * (cost e x + cost e b + cost e s) ≤ w.length + slack k ∧
      x.length * x.length ≤ g ∧ W.length ≤ g*g ∧ D W.length g ∧
      g + v.length ≤ w.length := by
  obtain ⟨p,v,s,W,hW,hv,hvt,rfl,hc,ht⟩ := h.big hm
  rcases ht with hp | ⟨a,x,g,b,rfl,hx,hg,hd⟩
  · exfalso
    apply hw
    refine ⟨W,v,p.length,hW,hv,?_⟩
    rw [← cost_zero hp]
    have hr' : r ≤ (p ++ v).length := by rw [length_append]; omega
    rw [List.take_append, Nat.sub_eq_zero_of_le hr', List.take_zero, List.append_nil]
    exact take_prefix _ _
  · refine ⟨a,x,g,b,v,s,W,hW,hv,hvt,rfl,?_,hx,hg,hd,?_⟩
    · simpa only [cost_append, cost_idle, Nat.zero_add, Nat.add_zero] using hc
    · simp only [length_append, length_replicate]
      omega

end

def initial (f : ℕ → α) (n : ℕ) := (List.range n).map f

@[simp] theorem initial_length (f : ℕ → α) (n : ℕ) : (initial f n).length = n := by
  simp [initial]

theorem initial_take (f : ℕ → α) {r n : ℕ} (h : r ≤ n) :
    (initial f n).take r = initial f r := by
  rw [initial, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rfl

def Realized (e : α) (A : List α → Prop) (D : ℕ → ℕ → Prop) (f : ℕ → α) : Prop :=
  ∀ n, ∃ w, Made e A D w ∧ initial f n <:+: w

/-- No compactness or asymptotic approximation in the conclusion.
The obstruction at length r forces prefixes of arbitrarily low density. -/
theorem Realized.quiet [DecidableEq α] {f : ℕ → α} (hf : Realized e A D f)
    {r : ℕ} (hw : ¬ElementaryPrefix e A (initial f r)) (K N : ℕ) :
    ∃ n > N, K * cost e (initial f n) < n := by
  let t := r + (N+K*K)*(N+K*K)
  let k := 2*K
  let n := N + r + slack k + k*t + 1
  by_cases hn : K * cost e (initial f n) < n
  · exact ⟨n, by unfold n; omega, hn⟩
  have hr : r ≤ n := by unfold n; omega
  have hbig : (initial f n).length + slack k + k*t < k * cost e (initial f n) := by
    rw [initial_length, show k * cost e (initial f n) =
      2 * (K * cost e (initial f n)) from Nat.mul_assoc 2 K _]
    unfold n at hn ⊢
    omega
  obtain ⟨W,hW,hv⟩ := hf n
  obtain ⟨a,x,g,b,v,s,Z,_,hv,hvt,he,_,hx,hg,_,_⟩ :=
    (hW.local_reduction hv k).forced_gap hbig (show r ≤ t by unfold t; omega)
      (by rwa [initial_take _ hr])
  have hlarge : N+K*K < g := by
    by_contra h
    have he' := hg.trans (Nat.mul_self_le_mul_self (Nat.le_of_not_gt h))
    have := hv.length_le
    unfold t at hvt
    omega
  have hsmall : K * x.length < g := by
    rcases Nat.lt_or_ge K x.length with hl | hl
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl (by omega)) hx
    · have := Nat.mul_le_mul_left K hl
      omega
  let p := replicate a e ++ x ++ replicate g e
  have hp : p <+: initial f n := by
    rw [he]
    exact ⟨b ++ v ++ s, by simp [p]⟩
  have heq : p = initial f p.length := by
    have hl := hp.length_le
    rw [initial_length] at hl
    exact (List.prefix_iff_eq_take.mp hp).trans (initial_take f hl)
  have len : p.length = a + x.length + g := by simp [p, Nat.add_assoc]
  refine ⟨p.length, by omega, ?_⟩
  rw [← heq, show cost e p = cost e x by simp [p]]
  exact (Nat.mul_le_mul_left K (cost_le _ _)).trans_lt (by omega)

end RowWindows
