import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Order.Zorn
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! # Symmetric relative cells on a countable support -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Entries

abbrev Square (I : Type*) := Matrix I I ℝ
abbrev Basis (I : Type*) [Fintype I] [DecidableEq I] := (Square I)ˣ

variable {I : Type*}

/-- The coordinates used in the finite local test. -/
def flat (A : Square I) : I × I → ℝ := fun ij => A ij.1 ij.2

theorem flat_injective : Function.Injective (flat (I := I)) := by
  intro A B h
  ext i j
  exact congrFun h (i,j)

def Bound (A : Square I) (b : ℝ) : Prop := ∀ i j, |A i j| ≤ b

variable [Fintype I]

def sep (A B : Square I) : ℝ := dist (flat A) (flat B)

theorem entry_le (A B : Square I) (i j : I) : |A i j - B i j| ≤ sep A B := by
  simpa [Real.dist_eq,flat,sep] using dist_le_pi_dist (flat A) (flat B) (i,j)

theorem sep_le {A B : Square I} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, |A i j - B i j| ≤ b) : sep A B ≤ b := by
  apply (dist_pi_le_iff hb).2
  rintro ⟨i,j⟩
  simpa [flat,Real.dist_eq] using h i j

theorem Bound.mul {A B : Square I} {a b : ℝ} (ha : Bound A a) (hb : Bound B b) :
    Bound (A * B) (Fintype.card I * (a * b)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : I, a * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
    _ = _ := by simp

theorem Bound.left {A : Square I} {a : ℝ} (h : Bound A a) (ha : 0 ≤ a)
    (B C : Square I) : sep (A * B) (A * C) ≤ Fintype.card I * (a * sep B C) := by
  have hn : 0 ≤ sep B C := dist_nonneg
  have hc : Bound (B-C) (sep B C) := fun i j => entry_le B C i j
  have hl := h.mul hc
  rw [mul_sub] at hl
  apply sep_le (by positivity)
  exact hl

variable [DecidableEq I]

def rel (x y : Basis I) : ℝ := sep ((x⁻¹ * y : Basis I) : Square I) 1

def Close (e : ℝ) (x y : Basis I) : Prop := rel x y ≤ e ∧ rel y x ≤ e

theorem Close.symm {x y : Basis I} {e : ℝ} (h : Close e x y) : Close e y x :=
  ⟨h.2,h.1⟩

theorem Close.refl {e : ℝ} (h : 0 ≤ e) (x : Basis I) : Close e x x := by
  simp [Close,rel,sep,h]

theorem near_bound {x y : Basis I} {e : ℝ} (h : rel x y ≤ e) (he : e ≤ 1) :
    Bound ((x⁻¹ * y : Basis I) : Square I) 2 := by
  intro i j
  have h₁ : |(1 : Square I) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have h₂ := (entry_le ((x⁻¹ * y : Basis I) : Square I) 1 i j).trans (h.trans he)
  exact (abs_le.mpr (by
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]))

theorem link {a b : Basis I} {c : ℝ} (hc : 0 ≤ c)
    (h : Bound ((a⁻¹ * b : Basis I) : Square I) c) (x y : Basis I) :
    sep ((a⁻¹ * x : Basis I) : Square I) ((a⁻¹ * y : Basis I) : Square I) ≤
      Fintype.card I * (c * sep ((b⁻¹ * x : Basis I) : Square I)
        ((b⁻¹ * y : Basis I) : Square I)) := by
  have hxy := h.left hc ((b⁻¹ * x : Basis I) : Square I) ((b⁻¹ * y : Basis I) : Square I)
  rw [← Units.val_mul,← Units.val_mul,mul_assoc (a⁻¹),mul_assoc (a⁻¹),
      mul_inv_cancel_left,mul_inv_cancel_left] at hxy
  exact hxy

end Entries

section Plot

variable {I : Type*} [Fintype I] [DecidableEq I]

def radius (a : ℝ) := 1/(2*a)

theorem radius_mem {a : ℝ} (ha : 1 ≤ a) : 0 < radius a ∧ radius a ≤ 1 := by
  have h : 0 < 2*a := by linarith
  exact ⟨one_div_pos.mpr h,(div_le_iff₀ h).mpr (by linarith)⟩

def compare (I : Type*) [Fintype I] : ℝ := Fintype.card I * (2:ℝ)

def plot (a : ℝ) (u x : Basis I) : I × I → ℝ :=
  a • flat ((u⁻¹ * x : Basis I) : Square I)

theorem plot_inj {a : ℝ} (ha : 1 ≤ a) (u : Basis I) :
    Function.Injective (plot a u) := by
  intro x y h
  have hp : a ≠ 0 := by linarith
  apply mul_left_cancel (a := u⁻¹)
  apply Units.ext
  apply flat_injective
  funext k
  exact mul_left_cancel₀ hp (congrFun h k)

theorem plot_distance {a : ℝ} (ha : 1 ≤ a) (u x y : Basis I) :
    dist (plot a u x) (plot a u y) =
      a * sep ((u⁻¹ * x : Basis I) : Square I) ((u⁻¹ * y : Basis I) : Square I) := by
  simp only [plot,dist_smul₀,Real.norm_of_nonneg (show 0 ≤ a by linarith),sep]

theorem plot_small {a : ℝ} (ha : 1 ≤ a) {u x y : Basis I}
    (hx : Close (radius a) u x) (hy : Close (radius a) u y) :
    dist (plot a u x) (plot a u y) ≤ 1 := by
  rw [plot_distance ha]
  have hp : 0 < a := by linarith
  calc
    _ ≤ a * (rel u x + rel u y) :=
      mul_le_mul_of_nonneg_left (dist_triangle_right _ _ (flat (1 : Square I))) hp.le
    _ ≤ a * (radius a + radius a) := mul_le_mul_of_nonneg_left (add_le_add hx.1 hy.1) hp.le
    _ = 1 := by unfold radius; field_simp; ring

/-- Both directions use the neighbourhood of the proposed centre only. -/
theorem plot_compare {a : ℝ} (ha : 1 ≤ a) {u x : Basis I}
    (hx : Close (radius a) u x) (y : Basis I) :
    a * rel x y ≤ compare I * dist (plot a u x) (plot a u y) ∧
      dist (plot a u x) (plot a u y) ≤ compare I * (a * rel x y) := by
  have hn : 0 ≤ a := by linarith
  have hu := link zero_le_two (near_bound hx.1 (radius_mem ha).2) y x
  have hv := link zero_le_two (near_bound hx.2 (radius_mem ha).2) y x
  rw [inv_mul_cancel,Units.val_one] at hu hv
  rw [dist_comm,plot_distance ha]
  unfold rel compare
  constructor
  · refine (mul_le_mul_of_nonneg_left hv hn).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left hu hn).trans_eq ?_
    ring

end Plot

section Net

variable {I W : Type*} [Fintype I] [DecidableEq I] {a : ℝ} {S : Set W} {X : W → Basis I}

/-- A relative matrix net on the actual support, with no compactness assumption. -/
theorem maximal_net (ha : 1 ≤ a) (X : W → Basis I) (S : Set W) :
    ∃ T ⊆ S, T.Pairwise (fun v w => ¬ Close (radius a) (X v) (X w)) ∧
      ∀ w ∈ S, ∃ v ∈ T, Close (radius a) (X v) (X w) := by
  let R := fun v w => ¬ Close (radius a) (X v) (X w)
  obtain ⟨T,hT⟩ := zorn_subset {T : Set W | T ⊆ S ∧ T.Pairwise R} (by
    intro C hc hd
    refine ⟨⋃₀ C,⟨?_,hd.pairwise_sUnion.mpr fun t ht => (hc ht).2⟩,fun _ ht =>
      subset_sUnion_of_mem ht⟩
    exact sUnion_subset fun _ ht => (hc ht).1)
  refine ⟨T,hT.1.1,hT.1.2,?_⟩
  intro w hw
  by_contra! hn
  have h : insert w T ⊆ S ∧ (insert w T).Pairwise R := by
    refine ⟨insert_subset hw hT.1.1,Set.pairwise_insert.mpr ⟨hT.1.2,?_⟩⟩
    intro v hv _
    exact ⟨fun h => hn v hv (Close.symm h),hn v hv⟩
  have h' : insert w T ⊆ T := hT.2 h (subset_insert _ _)
  exact hn w (h' (mem_insert _ _)) (Close.refl (radius_mem ha).1.le _)

structure Survey (X : W → Basis I) (S : Set W) (a : ℝ) where
  report : W → ℕ
  centre : ℕ → W
  valid : ∀ w, report w ≠ 0 ↔ w ∈ S
  near : ∀ w ∈ S, Close (radius a) (X (centre (report w))) (X w)
  separated : ∀ v ∈ S, ∀ w ∈ S, Close (radius a) (X (centre (report v)))
    (X (centre (report w))) → report v = report w

theorem survey [Nonempty W] (ha : 1 ≤ a) (X : W → Basis I) (hS : S.Countable) :
    Nonempty (Survey X S a) := by
  classical
  obtain ⟨T,ht,hd,hc⟩ := maximal_net ha X S
  haveI : Countable T := (hS.mono ht).to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat T
  choose g hg using fun w : S => show ∃ v : T, Close (radius a) (X v) (X w) from by
    obtain ⟨v,hv,h⟩ := hc w w.property
    exact ⟨⟨v,hv⟩,h⟩
  let d (w : W) := if h : w ∈ S then (f (g ⟨w,h⟩)).succ else 0
  let c (i : ℕ) := if h : ∃ v : T, (f v).succ = i then (Classical.choose h).val
                   else Classical.arbitrary W
  have hcd (w : W) (hw : w ∈ S) : c (d w) = (g ⟨w,hw⟩).val := by
    have h : ∃ v : T, (f v).succ = d w := ⟨g ⟨w,hw⟩, by simp [d,hw]⟩
    rw [show c (d w) = (Classical.choose h).val from dif_pos h]
    apply congrArg Subtype.val
    apply hf
    exact Nat.succ.inj ((Classical.choose_spec h).trans (by simp [d,hw]))
  refine ⟨⟨d,c,?_,?_,?_⟩⟩
  · intro w
    by_cases h : w ∈ S <;> simp [d,h]
  · intro w hw
    rw [hcd w hw]
    exact hg ⟨w,hw⟩
  · intro v hv w hw hc
    rw [hcd v hv,hcd w hw] at hc
    have he : g ⟨v,hv⟩ = g ⟨w,hw⟩ := by
      apply Subtype.ext
      by_contra h
      exact hd (g ⟨v,hv⟩).property (g ⟨w,hw⟩).property h hc
    simp [d,hv,hw,he]

theorem Survey.measurable [MeasurableSpace W] [MeasurableSingletonClass W]
    (r : Survey X S a) (hs : S.Countable) : Measurable r.report := by
  intro t _
  by_cases h : 0 ∈ t
  · apply MeasurableSet.of_compl
    apply Set.Countable.measurableSet
    apply hs.mono
    intro w hw
    apply (r.valid w).mp
    intro he
    exact hw (show r.report w ∈ t by rwa [he])
  · apply Set.Countable.measurableSet
    apply hs.mono
    intro w hw
    apply (r.valid w).mp
    intro he
    exact h (he ▸ (show r.report w ∈ t from hw))

end Net

section Zoom

theorem zoom {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) :
    ∃ j : ℕ, 1 < 2^j * t ∧ 2^j * t ≤ 2 := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (x := 1/t) (y := (2:ℝ))
    ((le_div_iff₀ hp).2 (by simpa)) (by norm_num)
  refine ⟨j+1,(div_lt_iff₀ hp).1 hj',?_⟩
  rw [pow_succ',mul_assoc]
  exact mul_le_of_le_one_right (by norm_num) ((le_div_iff₀ hp).1 hj)

variable {I : Type*} [Fintype I] [DecidableEq I] {x y : Basis I}

theorem rel_pos (hne : y ≠ x) : 0 < rel x y := by
  apply dist_pos.mpr
  intro h
  have he : x⁻¹ * y = 1 := Units.ext (flat_injective h)
  exact hne (inv_mul_eq_one.mp he).symm

theorem zoom_ball (x : Basis I) {a : ℝ} (ha : 1 ≤ a) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Basis I, dist (flat (y : Square I)) (flat (x : Square I)) < r →
      a * rel x y ≤ 1 := by
  let b := sep (x⁻¹ : Basis I).val 0
  have hb : 0 ≤ b := dist_nonneg
  have h : Bound (x⁻¹ : Basis I).val b := by
    intro i j
    simpa [b] using entry_le (x⁻¹ : Basis I).val 0 i j
  let C := a * (Fintype.card I * b)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1/(C+1),by positivity,?_⟩
  intro y hy
  have h' := h.left hb (y : Square I) (x : Square I)
  rw [← Units.val_mul,← Units.val_mul,inv_mul_cancel,Units.val_one] at h'
  have hm : sep (y : Square I) (x : Square I) * (C+1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < C+1)).1 hy.le
  have hd : 0 ≤ sep (y : Square I) (x : Square I) := dist_nonneg
  refine (mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ a)).trans ?_
  unfold C at hm
  linarith

end Zoom

end LocalTest.Masked.Atlas
end
