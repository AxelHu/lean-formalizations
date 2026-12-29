import RenewalWords

/-! Reading products from concatenated returns. The only invertibility
condition is on the maps induced by complete returns. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A X Y : Type*}

def alphabet (f : A → X → X) (b : X → Y) (c : Y → X) : Option A → X → X
  | none => c ∘ b
  | some i => f i

def run (f : A → X → X) (b : X → Y) (c : Y → X) (u : List A) := b ∘ branch f u ∘ c

def emit : List (List A) → List (Option A)
  | [] => []
  | u :: z => u.map some ++ none :: emit z

def headRun : List (Option A) → List A
  | [] => []
  | none :: _ => []
  | some i :: v => i :: headRun v

theorem emit_append (z t : List (List A)) : emit (z ++ t) = emit z ++ emit t := by
  induction z with
  | nil => simp [emit]
  | cons u z ih => simp [emit, ih, List.append_assoc]

theorem emit_length (z : List (List A)) : z.length ≤ (emit z).length := by
  induction z with
  | nil => exact le_rfl
  | cons u z ih =>
    simp only [List.length_cons,emit,List.length_append,List.length_map]
    omega

theorem cut (v : List (Option A)) :
    v = (headRun v).map some ∨ ∃ t, v = (headRun v).map some ++ none :: t := by
  induction v with
  | nil => exact Or.inl rfl
  | cons i v ih =>
    cases i with
    | none => exact Or.inr ⟨v,rfl⟩
    | some j =>
      rcases ih with h | ⟨t,h⟩
      · exact Or.inl (congrArg (List.cons (some j)) h)
      · exact Or.inr ⟨t,congrArg (List.cons (some j)) h⟩

def lag (v : List (Option A)) := (headRun v.reverse).length

def closed (v : List (Option A)) := v = [] ∨ ∃ t, v = t ++ [none]

theorem lag_cut (v : List (Option A)) :
    closed (v.take (v.length - lag v)) := by
  rcases cut v.reverse with h | ⟨t,h⟩
  · have l := congrArg List.length h
    simp only [List.length_reverse,List.length_map] at l
    exact Or.inl (by rw [lag,l,Nat.sub_self,List.take_zero])
  have e := congrArg List.reverse h
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at e
  have l := congrArg List.length e
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_reverse,
    List.length_map] at l
  have n : v.length - lag v = (t.reverse ++ [none]).length := by
    simp only [lag,List.length_append,List.length_cons,List.length_nil,List.length_reverse]
    omega
  right
  refine ⟨t.reverse,?_⟩
  rw [n,e,List.take_left]

theorem emit_closed (z : List (List A)) : closed (emit z) := by
  induction z with
  | nil => exact Or.inl rfl
  | cons u z ih =>
    right
    rcases ih with h | ⟨t,h⟩
    · exact ⟨u.map some,by rw [emit,h]⟩
    · exact ⟨u.map some ++ none :: t,by simp [emit,h]⟩

theorem branch_append (f : A → X → X) (u v : List A) (x : X) :
    branch f (u ++ v) x = branch f u (branch f v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => exact congrArg (f i) ih

section
variable (f : A → X → X) (b : X → Y) (c : Y → X)

theorem branch_map (u : List A) (x : X) :
    branch (alphabet f b c) (u.map some) x = branch f u x := by
  induction u with
  | nil => rfl
  | cons i u ih => exact congrArg (f i) ih

theorem emit_act (z : List (List A)) (x : X) :
    b (branch (alphabet f b c) (emit z) x) = branch (run f b c) z (b x) := by
  induction z with
  | nil => rfl
  | cons u z ih =>
    rw [emit,branch_append,branch_map]
    exact congrArg (run f b c u) ih

theorem closed_act {u : List (Option A)} (h : closed u) :
    ∃ R : Y → Y, ∀ x, b (branch (alphabet f b c) u x) = R (b x) := by
  rcases h with rfl | ⟨t,rfl⟩
  · exact ⟨id,fun _ => rfl⟩
  refine ⟨b ∘ branch (alphabet f b c) t ∘ c,fun x => ?_⟩
  rw [branch_append]
  rfl

variable {f b c} (bij : ∀ u, Function.Bijective (run f b c u))
include bij

theorem onto (v : List (Option A)) :
    Function.Surjective (b ∘ branch (alphabet f b c) v) := by
  suffices aux : ∀ u, Function.Surjective (b ∘ branch f u ∘ branch (alphabet f b c) v)
    from aux []
  induction v with
  | nil =>
    intro u y
    obtain ⟨x,hx⟩ := (bij u).2 y
    exact ⟨c x,hx⟩
  | cons i v ih =>
    intro u
    cases i with
    | none => exact (bij u).2.comp (ih [])
    | some j =>
      convert ih (u ++ [j]) using 1
      funext x
      simp only [Function.comp_apply,branch_append]
      rfl

theorem initial_inverse (v w : List (Option A))
    (len : v.length = w.length) (first : headRun v = headRun w)
    (same : b ∘ branch (alphabet f b c) v = b ∘ branch (alphabet f b c) w) :
    branch (alphabet f b c) v = branch (alphabet f b c) w := by
  rcases cut v with hv | ⟨s,hv⟩ <;> rcases cut w with hw | ⟨t,hw⟩
  · rw [hv,first]
    exact congrArg _ hw.symm
  · have a := congrArg List.length hv
    have d := congrArg List.length hw
    simp only [List.length_map,List.length_append,List.length_cons,first] at a d
    omega
  · have a := congrArg List.length hv
    have d := congrArg List.length hw
    simp only [List.length_map,List.length_append,List.length_cons,first] at a d
    omega
  rw [first] at hv
  generalize headRun w = u at hv hw
  rw [hv,hw] at same ⊢
  funext x
  have e := congrFun same x
  simp only [Function.comp_apply,branch_append,branch_map] at e ⊢
  exact congrArg (branch f u ∘ c)
    ((bij u).1 (a₁ := b (branch (alphabet f b c) s x))
      (a₂ := b (branch (alphabet f b c) t x)) e)

end

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A X Y : Type*}

def aligned (v w : List (Option A)) : Prop :=
  ∀ k, k ≤ v.length → k ≤ w.length → v.take k = w.take k

def pivot (v w : List (Option A)) := min (v.length - lag v) w.length

abbrev Side (A : Type*) := List (Option A) × List (Option A) × List (Option A)

def side (v w : List (Option A)) : Side A :=
  ((headRun v).map some, v.drop (pivot v w), w.drop (pivot v w))

theorem closed_common {v w : List (Option A)} (hv : aligned v w)
    (hw : closed w) : closed (v.take (pivot v w)) ∧ v.take (pivot v w) = w.take (pivot v w) := by
  have eq := hv (pivot v w) ((min_le_left _ _).trans (Nat.sub_le _ _)) (min_le_right _ _)
  refine ⟨?_,eq⟩
  rcases le_total (v.length - lag v) w.length with h | h
  · rw [pivot,min_eq_left h]
    exact lag_cut v
  rw [eq,pivot,min_eq_right h,List.take_length]
  exact hw

theorem length_side (v w : List (Option A)) :
    (((side v w).1.length : ℝ) + ((side v w).2.1.length + ((side v w).2.2.length : ℝ))) ≤
    (headRun v).length + (|(w.length : ℝ) - v.length| + 2 * lag v) := by
  simp only [side, List.length_map, List.length_drop]
  have lv : pivot v w ≤ v.length := (min_le_left _ _).trans (Nat.sub_le _ _)
  have lw : pivot v w ≤ w.length := min_le_right _ _
  rw [Nat.cast_sub lv, Nat.cast_sub lw]
  have aux : v.length ≤ (v.length - lag v) + lag v := by omega
  have a : (v.length : ℝ) ≤ (↑(v.length - lag v : ℕ) : ℝ) + lag v := by exact_mod_cast aux
  rcases le_total (v.length - lag v) w.length with h | h
  · rw [pivot,min_eq_left h]
    linarith only [a,le_abs_self ((w.length : ℝ) - v.length)]
  rw [pivot,min_eq_right h]
  linarith only [neg_le_abs ((w.length : ℝ) - v.length),
    Nat.cast_nonneg (α := ℝ) (lag v)]

private theorem cancel_right {g : X → Y} {r s : Y → Y} (onto : Function.Surjective g)
    (eq : r ∘ g = s ∘ g) : r = s := by
  funext y
  obtain ⟨x,rfl⟩ := onto y
  exact congrFun eq x

section
variable (f : A → X → X) (b : X → Y) (c : Y → X)
local notation "P" => branch (alphabet f b c)
local notation "Q" => branch (run f b c)

theorem at_pivot {v : List (Option A)} {z : List (List A)}
    (h : aligned v (emit z)) :
    ∃ R : Y → Y, b ∘ P v = R ∘ (b ∘ P (side v (emit z)).2.1) ∧
      Q z ∘ b = R ∘ (b ∘ P (side v (emit z)).2.2) := by
  let k := pivot v (emit z)
  obtain ⟨hv, he⟩ := closed_common h (emit_closed z)
  obtain ⟨R,hR⟩ := closed_act f b c hv
  have e (u : List (Option A)) (l : u.take k = v.take k) (x : X) :
      b (P u x) = R (b (P (u.drop k) x)) := by
    rw [← hR, ← l, ← branch_append,List.take_append_drop]
  refine ⟨R,funext (e v rfl),funext fun x => ?_⟩
  exact (emit_act f b c z x).symm.trans (e _ he.symm x)

variable {f b c} (bij : ∀ u, Function.Bijective (run f b c u))
include bij

/-- Two suffixes and a leading string convert either observation
into the other, even if the raw products cannot be cancelled. -/
theorem decode {v u : List (Option A)} {z t : List (List A)}
    (hv : aligned v (emit z)) (hu : aligned u (emit t)) (len : v.length = u.length)
    (tag : side v (emit z) = side u (emit t)) :
    P v = P u ↔ Q z = Q t := by
  obtain ⟨R,e,d⟩ := at_pivot f b c hv
  obtain ⟨S,a,h⟩ := at_pivot f b c hu
  have head : headRun v = headRun u := by
    have eq : (headRun v).map some = (headRun u).map some := congrArg Prod.fst tag
    exact (List.map_injective_iff.mpr (show Function.Injective (@some A)
      from fun _ _ e => Option.some.inj e)) eq
  rw [tag] at e d
  constructor
  · intro raw
    have r : R = S := cancel_right (onto bij _) (e.symm.trans (by rw [raw,a]))
    have surj : Function.Surjective b := onto bij []
    apply cancel_right surj
    rw [d,h,r]
  intro out
  have r : R = S := cancel_right (onto bij _) (d.symm.trans (by rw [out,h]))
  apply initial_inverse bij _ _ len head
  rw [e,a,r]

end

end Renewal
end
