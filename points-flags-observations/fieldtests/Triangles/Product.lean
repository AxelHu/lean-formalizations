import Triangles.Heads

/-! # Composition of signed triangular forms -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section ShiftBasis

open Matrix

variable {d : ℕ} {K T : Frame d} {s : Block d}

def unitEntry (x : ℝ) := if x = 0 then 1 else x

lemma nz (x : ℝ) : unitEntry x ≠ 0 := by
  by_cases h : x = 0 <;> simp [unitEntry,h]

lemma unitEntry_m : Measurable unitEntry :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_id

/-- The fallback at zero makes the word map total even on null events. -/
def axes (s : Block d) : Frame d where
  val := diagonal (fun i ↦ unitEntry (s i))
  inv := diagonal (fun i ↦ (unitEntry (s i))⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [nz]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [nz]

lemma axes_val (hs : ∀ i, s i ≠ 0) :
    (axes s).val = diagonal s := by
  simp [axes,unitEntry,hs]

def turn (s : Block d) (T : Frame d) := axes s * T * (axes s)⁻¹

lemma turn_left (s : Block d) (T : Frame d) (i j : Fin d) :
    (turn s T).val i j = unitEntry (s i) * T.val i j * (unitEntry (s j))⁻¹ := by
  change ((diagonal (fun i ↦ unitEntry (s i)) * T.val) * diagonal (fun i ↦ (unitEntry (s i))⁻¹)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma turn_lower (s : Block d) (hT : CutRecovery.Lower T) :
    CutRecovery.Lower (turn s T) := by
  have hx : (turn s T)⁻¹ = turn s T⁻¹ := by simp [turn,mul_assoc]
  constructor
  · intro i j h
    rw [turn_left,hT.left i j h,mul_zero,zero_mul]
  · intro i j h
    change ((turn s T)⁻¹).val i j = 0
    rw [hx,turn_left]
    change _ * T.inv i j * _ = _
    rw [hT.right i j h,mul_zero,zero_mul]
  · intro i
    rw [turn_left,hT.unit,mul_one,mul_inv_cancel₀ (nz _)]
  · intro i
    change ((turn s T)⁻¹).val i i = 1
    rw [hx,turn_left]
    change _ * T.inv i i * _ = _
    rw [hT.counit,mul_one,mul_inv_cancel₀ (nz _)]

lemma turn_move (hs : ∀ i, s i ≠ 0) (T : Frame d) :
    (turn s T).val * diagonal s = diagonal s * T.val := by
  rw [← axes_val hs]
  have e : turn s T * axes s = axes s * T := by
    rw [turn,mul_assoc,inv_mul_cancel,mul_one]
  exact congrArg Units.val e

end ShiftBasis

section ComposeAxes

open Matrix

variable {d : ℕ} {U K T : Frame d} {s t : Block d}

lemma normalized_mul {A B : Atlas.Square (Fin d)}
    (ha : ∀ i j, i < j → A i j = 0) (hb : ∀ i j, i < j → B i j = 0)
    (ha' : ∀ i, A i i = 1) (hb' : ∀ i, B i i = 1) :
    (∀ i j, i < j → (A * B) i j = 0) ∧ ∀ i, (A * B) i i = 1 := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge i l with hl | hl
    · rw [ha i l hl,zero_mul]
    · rw [hb l j (hl.trans_lt h),mul_zero]
  · intro i
    rw [Matrix.mul_apply,Finset.sum_eq_single i,ha',hb',one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h|h
      · rw [hb l i h,mul_zero]
      · rw [ha i l h,zero_mul]
    · simp

theorem lower_mul (hk : CutRecovery.Lower K) (ht : CutRecovery.Lower T) :
    CutRecovery.Lower (K*T) := by
  have h := normalized_mul hk.left ht.left hk.unit ht.unit
  have h' := normalized_mul ht.right hk.right ht.counit hk.counit
  exact ⟨h.1,h'.1,h.2,h'.2⟩

lemma lower_one : CutRecovery.Lower (1 : Frame d) := by
  have h : ∀ i j : Fin d, i < j → (1 : Atlas.Square (Fin d)) i j = 0 :=
    fun _ _ h ↦ Matrix.one_apply_ne h.ne
  exact ⟨h,h,Matrix.one_apply_eq,Matrix.one_apply_eq⟩

def compose (K : Frame d) (s : Block d) (T : Frame d) := K * turn s T

lemma signed_mul (hs : ∀ i, s i ≠ 0) (K T : Frame d) (t : Block d) :
    (compose K s T).val * diagonal (s*t) =
      (K.val * diagonal s) * (T.val * diagonal t) := by
  have hd : diagonal (s*t) = diagonal s * diagonal t := by
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  rw [hd]
  change K.val * (turn s T).val * _ = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc K.val (turn s T).val,
    turn_move hs]
  simp only [Matrix.mul_assoc]

theorem linked {V H : Frame d} (hx : Join U K T s) (hy : Join T H V t) :
    Join U (compose K s H) V (s*t) where
  word := lower_mul hx.word (turn_lower _ hy.word)
  tail := hy.tail
  nz := fun i ↦ mul_ne_zero (hx.nz i) (hy.nz i)
  product := by
    rw [signed_mul hx.nz]
    have hd : diagonal (s*t) = diagonal s * diagonal t := by
      rw [Matrix.diagonal_mul_diagonal]
      rfl
    rw [hd, ← Matrix.mul_assoc,hx.product, Matrix.mul_assoc _ T.val,
      hy.product, Matrix.mul_assoc (K.val * _)]

end ComposeAxes

section LinearForm

open Matrix Fibres

variable {d : ℕ} {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]

namespace Form

def pull (D : Form d W) {f : V → W} (hf : Measurable f) : Form d V where
  K := D.K ∘ f
  s := D.s ∘ f
  b := D.b ∘ f
  axes := fun i j ↦ (D.axes i j).comp hf
  lengths := fun i ↦ (D.lengths i).comp hf
  offsets := fun i ↦ (D.offsets i).comp hf

def empty (d : ℕ) (W : Type*) [MeasurableSpace W] : Form d W where
  K _ := 1
  s _ := 1
  b _ := 0
  axes := fun _ _ ↦ measurable_const
  lengths := fun _ ↦ measurable_const
  offsets := fun _ ↦ measurable_const

def linear (D : Form d W) (w : W) : Atlas.Square (Fin d) :=
  (D.K w).val * diagonal (D.s w)

def evaluate (D : Form d W) (w : W) (z : Block d) : Block d :=
  D.b w + D.linear w *ᵥ z

lemma linear_m (D : Form d W) (i j : Fin d) :
    Measurable (fun w ↦ D.linear w i j) := by
  simp only [linear,Matrix.mul_diagonal]
  exact (D.axes i j).mul (D.lengths j)

lemma evaluate_m (D : Form d W) {z : W → Block d}
    (hz : ∀ i, Measurable (fun w ↦ z w i)) (i : Fin d) :
    Measurable (fun w ↦ D.evaluate w (z w) i) := by
  simp only [evaluate,Pi.add_apply,mulVec,dotProduct]
  exact (D.offsets i).add (Finset.measurable_fun_sum _ (fun j _ ↦
    (D.linear_m i j).mul (hz j)))

lemma turn_m (D E : Form d W) : BorelFrame (fun w ↦ turn (D.s w) (E.K w)) := by
  intro i j
  simp only [turn_left]
  exact ((unitEntry_m.comp (D.lengths i)).mul (E.axes i j)).mul
    (unitEntry_m.comp (D.lengths j)).inv

end Form

end LinearForm

section WholeWords

open Matrix Fibres

variable {d : ℕ} {W : Type*} [MeasurableSpace W]

namespace Form

def addTail (D E : Form d W) : Form d W where
  K w := compose (D.K w) (D.s w) (E.K w)
  s w := D.s w * E.s w
  b w := D.evaluate w (E.b w)
  axes := by
    intro i j
    change Measurable (fun w ↦ ((D.K w).val * (turn (D.s w) (E.K w)).val) i j)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun a _ ↦
      (D.axes i a).mul (D.turn_m E a j)
  lengths := fun i ↦ (D.lengths i).mul (E.lengths i)
  offsets := D.evaluate_m E.offsets

lemma act (D E : Form d W) (w : W) (hs : ∀ i, D.s w i ≠ 0) (z : Block d) :
    (D.addTail E).evaluate w z = D.evaluate w (E.evaluate w z) := by
  change D.evaluate w (E.b w) + ((compose (D.K w) (D.s w) (E.K w)).val *
    diagonal (D.s w * E.s w)) *ᵥ z = _
  rw [signed_mul hs]
  simp only [evaluate,linear,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]

lemma step {D E : Form d W} {w : W} {U T V : Frame d}
    (h : Join U (D.K w) T (D.s w)) (h' : Join T (E.K w) V (E.s w)) :
    Join U ((D.addTail E).K w) V ((D.addTail E).s w) :=
  linked h h'

end Form

variable {A : Type u} [MeasurableSpace A] {Ξ : Type*} [MeasurableSpace Ξ]
    {R : Ξ × A → Ξ}

def leadingPair {n : ℕ} (x : Ξ × (Fin (n+1) → A)) := (x.1,x.2 0)

def nextPair (R : Ξ × A → Ξ) {n : ℕ} (x : Ξ × (Fin (n+1) → A)) : Ξ × (Fin n → A) :=
  (R (leadingPair x),fun i ↦ x.2 i.succ)

lemma leadingPair_m (n : ℕ) :
    Measurable (leadingPair (Ξ := Ξ) (A := A) (n := n)) :=
  measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)

lemma nextPair_m (hR : Measurable R) (n : ℕ) : Measurable (nextPair (n := n) R) :=
  (hR.comp (leadingPair_m n)).prodMk (measurable_pi_lambda _ fun i ↦
    (measurable_pi_apply i.succ).comp measurable_snd)

def product (L : Form d (Ξ × A)) (hR : Measurable R) : ∀ n : ℕ, Form d (Ξ × (Fin n → A))
  | 0 => Form.empty _ _
  | n+1 => (L.pull (leadingPair_m n)).addTail ((product L hR n).pull (nextPair_m hR n))

def atSample (n : ℕ) (x : Ξ × (ℕ → A)) := (x.1,takeWord n x.2)
def now (x : Ξ × (ℕ → A)) := (x.1,letter x)

lemma atSample_m (n : ℕ) : Measurable (atSample (Ξ := Ξ) (A := A) n) :=
  measurable_fst.prodMk ((measurable_takeWord n).comp measurable_snd)

lemma now_m : Measurable (now (Ξ := Ξ) (A := A)) :=
  measurable_fst.prodMk measurable_letter

end WholeWords

end Triangles
end
