module

public import CommutingLifts.LieVerticesYoungBinomial
public import CommutingLifts.LieVerticesYoungGradeCompression

/-!
# The pivot term of a homogeneous primitive
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A}

def Positive (w : A → Multiset D) := ∀ a, 0 < (w a).card

theorem Positive.rest (hw : Positive w) (x : A) : Positive (newWeight w x) := by
  intro b
  have h := hw b.1.val
  rw [newWeight,Multiset.card_add]
  omega

theorem copies_injective (h : 0 < α.card) : Function.Injective (fun n : ℕ => n • α) := by
  intro i j hij
  have he := congrArg Multiset.card hij
  change (i • α).card = (j • α).card at he
  rw [Multiset.card_nsmul,Multiset.card_nsmul] at he
  exact Nat.eq_of_mul_eq_mul_right h he

theorem axis_word (x : A) (v : List A) (h : axis x (letterWord K v) ≠ 0) :
    v = List.replicate v.length x := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [cons_eq_mul,map_mul,axis_X] at h
    by_cases he : a = x
    · subst a
      rw [List.length_cons,List.replicate_succ,← ih (right_ne_zero_of_mul h)]
    rw [ite_eq_right he,zero_mul] at h
    contradiction

theorem axis_power (x : A) (i : ℕ) : axis x (X K x ^ i) = X K x ^ i := by
  rw [map_pow,axis_X,ite_eq_left rfl]

theorem axis_of_grade (hw : Positive w) {u : W K A} (hu : u ∈ homogeneous K w α)
    (hn : axis x u ≠ 0) : ∃ m : ℕ, m • w x = α ∧ ∃ r : K, axis x u = r • X K x ^ m := by
  induction hu using span_induction with
  | mem _ h =>
    obtain ⟨v,hv,rfl⟩ := h
    have he := axis_word x v hn
    refine ⟨v.length,?_,1,?_⟩
    · rw [← degree_replicate,← he]
      exact hv
    have ee : letterWord K v = X K x ^ v.length := by rw [power_word,← he]
    rw [ee,one_smul,axis_power]
  | zero => rw [map_zero] at hn; contradiction
  | add a b _ _ ha hb =>
    rw [map_add] at hn ⊢
    by_cases h₁ : axis x a = 0
    · rw [h₁,zero_add] at hn ⊢
      exact hb hn
    by_cases h₂ : axis x b = 0
    · rw [h₂,add_zero]
      exact ha h₁
    obtain ⟨m,hm,c,hc⟩ := ha h₁
    obtain ⟨n,hn't,d,hd⟩ := hb h₂
    have he : m = n := copies_injective (hw x) (hm.trans hn't.symm)
    subst n
    exact ⟨m,hm,c+d,by rw [add_smul,hc,hd]⟩
  | smul r a _ ha =>
    rw [map_smul] at hn ⊢
    obtain ⟨m,hm,c,hc⟩ := ha (by intro e; rw [e,smul_zero] at hn; contradiction)
    exact ⟨m,hm,r*c,by rw [hc,mul_smul]⟩

theorem axis_witness (hw : Positive w) {u : W K A} (hu : u ∈ piece K w α)
    (hn : axis x u ≠ 0) : ∃ m : ℕ, 0 < m ∧ m • w x = α ∧
    X K x ^ m ∈ primitives K A ∧ ∃ r : K, axis x u = r • X K x ^ m := by
  obtain ⟨m,hm,r,hr⟩ := axis_of_grade hw hu.1 hn
  have hr' : r ≠ 0 := by intro h; rw [hr,h,zero_smul] at hn; contradiction
  have hp : axis x u ∈ primitives K A := axis_prim hu.2
  rw [hr] at hp
  have hn' : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hp
    exact hr' (scalar_primitive _ hp)
  refine ⟨m,hn',hm,?_,r,hr⟩
  simpa only [smul_smul,inv_mul_cancel₀ hr',one_smul] using
    (primitives K A).smul_mem r⁻¹ hp

end
end CommutingLifts.LieVertices.Young
