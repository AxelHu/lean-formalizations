import Atlas.Counting
import Coded.Charts

/-! # Lifts up to sign and annular tests at all distances -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Signs

variable {I A G : Type*} [Fintype I] [DecidableEq I] [Monoid G]

/-- A choice of lifts, required to multiply only up to sign.  A faithful
matrix representation is the special case with no changes of sign. -/
structure Lifts (g : G → Basis I) : Prop where
  inj : Function.Injective g
  one : g 1 = 1
  mul : ∀ x y, (g (x*y) : Square I) = (g x : Square I) * (g y : Square I) ∨
                  (g (x*y) : Square I) = -((g x : Square I) * (g y : Square I))

theorem Lifts.word {g : G → Basis I} (hg : Lifts g) (s : List G) :
    (g s.prod : Square I) = (s.map fun x => (g x : Square I)).prod ∨
    (g s.prod : Square I) = -(s.map fun x => (g x : Square I)).prod := by
  induction s with
  | nil => simp [hg.one]
  | cons x s ih =>
    simp only [List.prod_cons,List.map_cons]
    rcases hg.mul x s.prod with hp|hp <;> rw [hp] <;>
      rcases ih with eq|eq <;> simp [eq]
    exact Or.inl (neg_neg _)

theorem Lifts.finite {g : G → Basis I} (hg : Lifts g) {n : ℕ}
    (L : A → G) (w : Fin n → A) :
    (g (position L w) : Square I) = position (fun i => (g (L i) : Square I)) w ∨
    (g (position L w) : Square I) = -position (fun i => (g (L i) : Square I)) w := by
  simpa only [position,List.map_ofFn,Function.comp_def] using hg.word (List.ofFn (L ∘ w))

theorem Lifts.signed {g : G → Basis I} (hg : Lifts g) {n : ℕ}
    (L : A → G) (w : Fin n → A) (u : Basis I) (a : ℝ) :
    let R := a • (↑u⁻¹ : Square I)
    let T := fun i => (g (L i) : Square I)
    (∀ i j, plot a u (g (position L w)) (i,j) = (R * position T w) i j) ∨
    (∀ i j, plot a u (g (position L w)) (i,j) = -((R * position T w) i j)) := by
  dsimp only
  rcases hg.finite L w with h|h
  · left
    intro i j
    simp only [plot,Pi.smul_apply,flat,Units.val_mul,h,Matrix.smul_mul,Matrix.smul_apply]
  · right
    intro i j
    simp only [plot,Pi.smul_apply,flat,Units.val_mul,h,Matrix.smul_mul,Matrix.smul_apply,
      Matrix.mul_neg,Matrix.neg_apply,smul_neg]

end Signs

section Translate

variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] {g : G → Basis I}

/-- Passing from a lift of a difference to the difference of lifts is
harmless in a symmetric coefficient box. -/
theorem Lifts.box (hg : Lifts g) (P Q : G) (b : ℝ) :
    Bound ((g P)⁻¹ * g Q : Basis I).val b ↔ Bound (g (P⁻¹*Q) : Square I) b := by
  have h := hg.mul P (P⁻¹ * Q)
  rw [mul_inv_cancel_left] at h
  rcases h with h|h
  · rw [Units.val_mul,h,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  rw [Units.val_mul,h,mul_neg,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  simp [Bound]

theorem Lifts.translate (hg : Lifts g) (Z : G) {P Q : G} {b : ℝ}
    (h : Fits b (g P) (g Q)) : Fits b (g (Z*P)) (g (Z*Q)) := by
  simp only [Fits,hg.box,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h ⊢
  exact h

variable {A : Type*}

theorem shift_take (L : A → G) (i j : ℕ) (w : ℕ → A) :
    position L (takeWord (i+j) w) =
      position L (takeWord i w) * position L (takeWord j (tailSeq i w)) := by
  induction i generalizing w with
  | zero => simp [position,takeWord,tailSeq]
  | succ i ih =>
    rw [Nat.succ_add,position_step,position_step,mul_assoc]
    simp only [takeWord,Fin.val_zero,Fin.val_succ]
    congr 1
    have he := ih (tailSeq 1 w)
    simpa [tailSeq,takeWord,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he

end Translate

section Annulus

variable {I G Z : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Z]
    {g : G → Basis I} {a : ℝ} {P : Finset G} {S : Set G} {V : G → Measure Z}
    {u : Parameters} {l : ℕ}

/-- Local tests on relative displacement, at radii starting at 1/a.
The geometric losses are fixed before the word, mask or chart is chosen. -/
def Annular (g : G → Basis I) (S : Set G) (V : G → Measure Z)
    (u : Parameters) (l : ℕ) (a : ℝ) : Prop :=
  ∀ j : ℕ, ∀ x ∈ S, ∀ i : ℕ, u.first ≤ i → i ≤ l →
    ∃ E : Set Z, MeasurableSet E ∧
      (∀ y ∈ S, 2^j * (a * rel (g x) (g y)) ≤ compare I * (1/(2:ℝ)^i) →
        u.b ≤ (V y).real E) ∧
      (∀ y ∈ S, (2:ℝ)^(-(u.τ*i)) ≤ compare I * (2^j * (a * rel (g x) (g y))) →
        2^j * (a * rel (g x) (g y)) ≤ compare I → (V y).real E ≤ (2:ℝ)^(-(u.γ*i)))

theorem Annular.tests (ht : Annular g S V u l a) (ha : 1 ≤ a)
    (hp : ∀ x ∈ P, x ∈ S) (v : Basis I)
    (hv : ∀ x ∈ P, Close (radius a) v (g x)) :
    Tests V P (fun x y => dist (plot a v (g x)) (plot a v (g y))) u l := by
  intro j x hx i hi hi'
  obtain ⟨E,hE,h₁,h₂⟩ := ht j x (hp x hx) i hi hi'
  have hc : 0 ≤ compare I := by unfold compare; positivity
  have hj : 0 ≤ (2:ℝ)^j := by positivity
  refine ⟨E,hE,?_,?_⟩
  · intro y hy he
    apply h₁ y (hp y hy)
    apply (mul_le_mul_of_nonneg_left (plot_compare ha (hv x hx) (g y)).1 hj).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hc
  · intro y hy hlo hhi
    have he := plot_compare ha (hv x hx) (g y)
    apply h₂ y (hp y hy)
    · refine hlo.trans ?_
      rw [mul_left_comm (compare I)]
      exact mul_le_mul_of_nonneg_left he.2 hj
    · refine (mul_le_mul_of_nonneg_left he.1 hj).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right hc hhi

theorem local_cube (hg : Function.Injective g) (ha : 1 ≤ a) (v : Basis I)
    (hv : ∀ x ∈ P, Close (radius a) v (g x)) :
    Cube.Good P (fun x => plot a v (g x)) :=
  ⟨fun _ _ _ _ he => hg (plot_inj ha v he),
    fun x hx y hy => plot_small ha (hv x hx) (hv y hy)⟩

end Annulus

section Reading

variable {I A G Y M : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace Y]
    [Group G] [MeasurableSpace G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {g : G → Basis I} {L : A → G} {a : ℝ} {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {m : A → M} {E : Set A} {x : A}
    {n k l : ℕ} {u : Parameters} {hv : Measurable v} {S : Set (Fin n → A)}
theorem Survey.reading [StandardBorelSpace A]
    (r : Survey (g ∘ position L) S a)
    (ha : 1 ≤ a) (hg : Lifts g) (hm : Measurable m) (hf : E.Finite)
    (hs : S.Countable) (hs' : ∀ᵐ w ∂iid p, takeWord n w ∈ S)
    (ht : Annular g (position L '' S) (row p G hv k) u l a) :
    Reading I p L m E x r.report hv u k l := by
  have he := measurable_evidence hm (measurable_blank hf x) (r.measurable hs)
  have ho : ∀ᵐ b ∂(iid p).map (evidence m (blank E x) r.report), b.2.2 ≠ 0 := by
    rw [ae_map_iff he.aemeasurable (show MeasurableSet {b : Bundle A M ℕ n | b.2.2 ≠ 0}
      from (measurableSet_singleton (0 : ℕ)).compl.preimage measurable_snd.snd)]
    exact hs'.mono fun w hw => (r.valid _).mpr hw
  filter_upwards [ho] with b hb
  intro P _ hp
  let c := g (position L (r.centre b.2.2))
  have valid (y : G) (hy : y ∈ P) : y ∈ position L '' S ∧ Close (radius a) c (g y) := by
    obtain ⟨w,_,hw,rfl⟩ := hp y hy
    have hw' := (r.valid w).mp (hw ▸ hb)
    refine ⟨⟨w,hw',rfl⟩,?_⟩
    have h' := r.near w hw'
    rwa [hw] at h'
  have hd := fun y hy => (valid y hy).2
  refine ⟨fun j => (g (L j) : Square I),a • (↑c⁻¹ : Square I),
    fun y => plot a c (g y),?_,local_cube hg.inj ha c hd,
    ht.tests ha (fun y hy => (valid y hy).1) c hd⟩
  intro y hy
  obtain ⟨w,hw,_,rfl⟩ := hp y hy
  exact ⟨w,hw,hg.signed L w c a⟩

end Reading

end LocalTest.Masked.Atlas
end
