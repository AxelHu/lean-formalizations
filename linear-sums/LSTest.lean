import LSDigit
import LSAllocation
import LSExtension

/-! Combining the witness rule with all simultaneous label classes.
A label is allowed an arbitrary real input above the test rate. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

theorem support_of_active {ι : Type*} (I : Finset ι) (c : ι → ℝ) :
    ∃ ws : List ℝ, ws.length ≤ I.card ∧ (∀ w ∈ ws, w ≠ 0) ∧
      ∀ D : Finset ℝ, ∀ z : ι → ℝ, (∀ i ∈ I, c i ≠ 0 → z i ∈ D) →
        (∑ i ∈ I, c i * z i) ∈ lin D ws := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,by simp,?_⟩
    intro D z _
    rw [sum_empty]
    exact mem_singleton_self 0
  | @insert i I hi ih =>
    obtain ⟨ws,hl,hn,hs⟩ := ih
    by_cases he : c i = 0
    · refine ⟨ws,by rw [card_insert_of_notMem hi]; omega,hn,?_⟩
      intro D z hz
      rw [sum_insert hi,he,zero_mul,zero_add]
      exact hs D z (fun j hj => hz j (mem_insert_of_mem hj))
    · refine ⟨c i :: ws,by rw [List.length_cons,card_insert_of_notMem hi]; omega,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hm
        · exact he
        · exact hn _ hm
      · intro D z hz
        rw [sum_insert hi]
        exact mem_add.mpr ⟨c i*z i,mem_image_of_mem _ (hz i (mem_insert_self _ _) he),
          _, hs D z (fun j hj => hz j (mem_insert_of_mem hj)), rfl⟩

theorem zero_lin (ws : List ℝ) : lin 0 ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [lin,dil_zero_set,ih,zero_add]

theorem zero_digit (as : List ℝ) (r b : ℕ) {ε : ℝ} (he : 0 < ε) :
    GoodDigit as r 0 ε 1 b 0 := by
  constructor
  · exact ⟨0,mem_singleton_self _⟩
  · intro z hz
    have h : z = 0 := mem_singleton.mp hz
    exact ⟨by simp [h],0,by simp [h]⟩
  · intro P hp t _ _
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card hp)
  · intro ws _ _
    rw [zero_lin]
    have hc : count (2^b) (0 : Finset ℝ) ≤ 1 :=
      card_image_le.trans (by change #({0} : Finset ℝ) ≤ 1; simp)
    apply le_trans (b:=1)
    · exact_mod_cast hc
    · apply Real.one_le_exp_iff.mpr
      exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
        (Nat.cast_nonneg _)

theorem digit_with_zero (as : List ℝ) (ha : ∀ a ∈ as, a ≠ 0) (r : ℕ)
    {s ε : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∃ b ≥ H, ∃ D : Finset ℝ,
      GoodDigit as r s ε C b D := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact ⟨1,one_pos,fun H => ⟨H,le_rfl,0,zero_digit as r H he⟩⟩
  · exact finite_digit as ha r h hu he

structure LabelClass (κ : Type*) where
  source : Row κ
  target : Row κ
  first : Fin source.n
  branch : Assignment source target
  colors : matchesColor branch
  scale : ℝ

variable {κ : Type*} {R : Set (Row κ)} {d : Row κ → ℝ} {f : κ → ℝ}

def contribution (g : LabelClass κ) (p : Input g.source) : ℝ :=
  g.scale * value g.target (pull g.branch p)

theorem cancel_expensive (g : LabelClass κ) (hr : Rule R d f)
    (hf : ∀ i, 0 ≤ f i) (hg : g.source ∈ R) (ht : g.target ∈ R)
    {s : ℝ} (h : d g.target ≤ s) (hs : s < 1) :
    ∃ p : Input g.source, value g.source p = 1 ∧
       (contribution g p ≠ 0 → d g.source ≤ s) := by
  rcases allocation_alternative g.branch g.colors g.first with hz|hw
  · obtain ⟨p,hp,he⟩ := hz
    exact ⟨p,hp,fun hne => (hne (by rw [contribution,he,mul_zero])).elim⟩
  · obtain ⟨e,_⟩ := hw
    obtain ⟨p,hp⟩ := one_position _ g.first
    refine ⟨p,hp,fun _ => ?_⟩
    have hle := min_le_iff.mp ((hr _ hg _ ht e).trans h)
    have h' := hle.resolve_left (not_le.mpr hs)
    linarith [cost_nonneg e hf]

/-- Simultaneous finite test. Positions with high source rate can take
arbitrary inputs. Only the lower-rate sources have a common digit alphabet. -/
theorem joint_test {ι : Type*} [Fintype ι] (g : ι → LabelClass κ)
    (hr : Rule R d f) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, (g i).source ∈ R) (ht : ∀ i, (g i).target ∈ R)
    {s ε : ℝ} (hs : 0 ≤ s) (hu : s < 1) (he : 0 < ε)
    (htest : ∀ i, d (g i).target ≤ s) :
    ∃ p : ∀ i, Input (g i).source, (∀ i, value (g i).source (p i) = 1) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∃ b ≥ H, ∃ D S : Finset ℝ,
      D.Nonempty ∧ (∀ z ∈ D, (0 ≤ z ∧ z < 1) ∧ ∃ k : ℤ, (2:ℝ)^b*z = k) ∧
      (∀ P ⊆ D, ∀ t ≤ b, Short (2^t) P →
        (P.card : ℝ) * Real.exp ((s*Real.log 2)*t) ≤ C*D.card) ∧
      (count (2^b) S : ℝ) ≤ Real.exp (((s+ε)*Real.log 2)*b) ∧
      ∀ z : ι → ℝ, (∀ i, d (g i).source ≤ s → z i ∈ D) →
        (∑ i, contribution (g i) (p i) * z i) ∈ S := by
  choose p hp ha using fun i => cancel_expensive (g i) hr hf (hg i) (ht i) (htest i) hu
  let c := fun i => contribution (g i) (p i)
  obtain ⟨ws,hl,hn,hcover⟩ := support_of_active univ c
  obtain ⟨C,hC,h⟩ := digit_with_zero ws hn (Fintype.card ι) hs hu.le he
  refine ⟨p,hp,C,hC,?_⟩
  intro H
  obtain ⟨b,hb,D,hD⟩ := h H
  exact ⟨b,hb,D,lin D ws,hD.exists_digit,hD.values,hD.local_mass,
    hD.linear ws hl (fun _ hw => hw), fun z hz =>
      hcover D z (fun i _ hc => hz i (ha i hc))⟩

end LinearSums
