import ReturnPlane.Renewal

/-! # A joint sample of the two products -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

scoped instance listSpace (A : Type*) : MeasurableSpace (List A) := ⊤
scoped instance listSingleton (A : Type*) : MeasurableSingletonClass (List A) :=
  ⟨fun _ => trivial⟩
scoped instance blockSpace (A : Type*) : MeasurableSpace (Option A) := ⊤
scoped instance blockSingleton (A : Type*) : MeasurableSingletonClass (Option A) :=
  ⟨fun _ => trivial⟩

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (p : Measure A) [IsProbabilityMeasure p]

def draw (n : ℕ) : Measure (List A) := (independent p).map (chunk n)

theorem meas_chunk (n : ℕ) : Measurable (chunk n : Path A → List A) :=
  fun s _ => chunk_m n (· ∈ s)

instance draw_prob (n : ℕ) : IsProbabilityMeasure (draw p n) :=
  Measure.isProbabilityMeasure_map (meas_chunk n).aemeasurable

omit [IsProbabilityMeasure p] in
theorem size_draw (n : ℕ) : ∀ᵐ w ∂draw p n, w.length = n := by
  apply (ae_map_iff (meas_chunk n).aemeasurable (Set.to_countable _).measurableSet).mpr
  exact ae_of_all _ (fun x => length_chunk n x)

def startPair (n : ℕ) (x : Path A) := (x 0,chunk n (shift 1 x))

theorem startPair_preserving (n : ℕ) :
    MeasurePreserving (startPair n) (independent p) (p.prod (draw p n)) := by
  let fst := fun x : Path A => x 0
  let snd := chunk n ∘ shift (A := A) 1
  have mf : Measurable fst := measurable_pi_apply 0
  have ms : Measurable snd := (meas_chunk n).comp (measurable_shift _)
  have m : Measurable (startPair n : Path A → A × List A) := mf.prodMk ms
  have e : startPair n ∘ splice 1 = Prod.map fst snd := by
    funext z
    apply Prod.ext
    · simp [startPair,splice,fst]
    change chunk n (shift 1 (splice 1 z)) = chunk n (shift 1 z.2)
    apply congrArg List.ofFn
    funext i
    simp [shift,splice]
  have a : (independent p).map fst = p := Measure.infinitePi_map_eval (fun _ : ℤ => p) 0
  have b : (independent p).map snd = draw p n := by
    rw [← Measure.map_map (meas_chunk n) (measurable_shift 1), independent_shift]
    rfl
  refine ⟨m,?_⟩
  calc
    _ = (joint (independent p) 1).map (startPair n) := by rw [independent_splice]
    _ = _ := by
      rw [joint,Measure.map_map m (measurable_splice _),e,← Measure.map_prod_map _ _ mf ms,a,b]

theorem draw_cons (n : ℕ) :
    draw p (n+1) = (p.prod (draw p n)).map (Function.uncurry List.cons) := by
  have m := startPair_preserving p n
  rw [← m.map_eq,Measure.map_map (measurable_of_countable _) m.measurable]
  unfold draw
  congr 1
  funext x
  rw [Nat.add_comm,chunk_add,chunk_one]
  simp [startPair]

theorem draw_sum (n : ℕ) (F : List A → ℝ≥0∞) :
    (∫⁻ w, F w ∂draw p (n+1)) = ∑' i, p {i} * ∫⁻ w, F (i :: w) ∂draw p n := by
  rw [draw_cons,lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable,lintegral_countable']
  exact tsum_congr fun i => mul_comm _ _

omit [IsProbabilityMeasure p] in
theorem draw_take (n k : ℕ) (h : n ≤ k) :
    MeasurePreserving (List.take n) (draw p k) (draw p n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨measurable_of_countable _,?_⟩
  unfold draw
  rw [Measure.map_map (measurable_of_countable _) (meas_chunk _)]
  congr 1
  funext x
  rw [Function.comp_apply, chunk_add]
  conv_lhs => arg 1; rw [← length_chunk n x]
  exact List.take_left

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

variable {A : Type*}

theorem cases_sum (F : Option A → ℝ≥0∞) : ∑' i, F i = F none + ∑' i, F (some i) := by
  let e : Unit ⊕ A ≃ Option A :=
    ⟨Sum.elim (fun _ => none) some, (fun s => s.elim (.inl ()) .inr),
      fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩
  rw [← e.tsum_eq F,ENNReal.summable.tsum_sum ENNReal.summable]
  simp [e]

namespace Blocks

variable (d : Blocks A)

def prob : Option A → ℝ≥0∞
  | none => d.t
  | some i => d.p i

def raw : Measure (Option A) := Measure.sum fun a => d.prob a • Measure.dirac a

instance raw_prob : IsProbabilityMeasure d.raw where
  measure_univ := by
    rw [raw, Measure.sum_apply _ MeasurableSet.univ,cases_sum]
    simpa [prob,Measure.smul_apply] using d.total

theorem raw_atom (a : Option A) : d.raw {a} = d.prob a := by
  rw [raw,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single a]
  · simp [Measure.smul_apply]
  intro j hj
  simp [Measure.smul_apply,hj]

variable [Countable A]

/-- Expose one emitted letter. A non-marker leaves the run count
unchanged and the suffix of its run has the starting law. -/
theorem emit_cons (k : ℕ) (F : List (Option A) → ℝ≥0∞) :
    (∫⁻ z, F (emit z) ∂draw d.law (k+1)) =
      d.t * (∫⁻ z, F (none :: emit z) ∂draw d.law k) +
        ∑' i, d.p i * ∫⁻ z, F (some i :: emit z) ∂draw d.law (k+1) := by
  rw [draw_sum,lists]
  congr 1
  · rw [law_atom,show d.mass [] = d.t from one_mul _]
    rfl
  apply tsum_congr
  intro i
  rw [draw_sum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  rw [law_atom,law_atom,mass_cons,mul_assoc]
  rfl

/-- With at least n runs available, the first n emitted letters have
the original product law. No random-time independence is an input. -/
theorem fill (n k : ℕ) (long : n ≤ k) (F : List (Option A) → ℝ≥0∞) :
    (∫⁻ z, F ((emit z).take n) ∂draw d.law k) = ∫⁻ w, F w ∂draw d.raw n := by
  induction n generalizing k F with
  | zero =>
    have e : ∀ᵐ w ∂draw d.raw 0, w = [] :=
      (size_draw d.raw _).mono fun _ hw => List.length_eq_zero_iff.mp hw
    refine Eq.trans ?_ (lintegral_congr_ae (e.mono fun w hw => congrArg F hw)).symm
    simp
  | succ n ih =>
    obtain _ | k := k
    · omega
    rw [d.emit_cons k (fun w => F (w.take (n+1))),draw_sum,cases_sum]
    simp only [raw_atom,prob,List.take_succ_cons]
    rw [ih k (by omega) (fun w => F (none :: w))]
    congr 1
    apply tsum_congr
    intro i
    rw [ih (k+1) (by omega) (fun w => F (some i :: w))]

theorem raw_preserving (n k : ℕ) (long : n ≤ k) :
    MeasurePreserving (fun z => (emit z).take n) (draw d.law k) (draw d.raw n) := by
  refine ⟨measurable_of_countable _,?_⟩
  apply Measure.ext_of_lintegral
  intro F m
  rw [lintegral_map m (measurable_of_countable _)]
  exact d.fill n k long F

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

variable {A I X : Type*}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (p : Measure A) [IsProbabilityMeasure p]

/-- Product factorisation across a deterministic cut. -/
theorem split_draw (m n : ℕ) :
    MeasurePreserving (Function.uncurry (· ++ ·)) ((draw p m).prod (draw p n))
      (draw p (m+n)) := by
  let P := independent p
  have spliceMP : MeasurePreserving (splice m) (P.prod P) P :=
    ⟨measurable_splice _,independent_splice _ _⟩
  have shiftMP : MeasurePreserving (shift m) P P := ⟨measurable_shift _,independent_shift _ _⟩
  have part (k : ℕ) : MeasurePreserving (chunk k) P (draw p k) := ⟨meas_chunk _,rfl⟩
  have pair := (part m).prod ((part n).comp shiftMP)
  let join : List A × List A → List A := fun u => u.1 ++ u.2
  have mj : Measurable join := measurable_of_countable _
  have eq : join ∘ Prod.map (chunk m) (chunk n ∘ shift m) = chunk (m+n) ∘ splice (A := A) m := by
    funext z
    have a : chunk m (splice m z) = chunk m z.1 := by
      apply congrArg List.ofFn
      funext i
      have h : (i.val : ℤ) < m := by exact_mod_cast i.isLt
      simp [splice,h]
    have b : chunk n (shift m (splice m z)) = chunk n (shift m z.2) := by
      apply congrArg List.ofFn
      funext i
      simp [shift,splice]
    change _ = chunk (m+n) (splice m z)
    rw [chunk_add,a,b]
    rfl
  refine ⟨mj,?_⟩
  change ((draw p m).prod (draw p n)).map join = _
  rw [← pair.map_eq,Measure.map_map mj pair.measurable,eq]
  exact ((part _).comp spliceMP).map_eq

theorem blocked_draw {q : Measure I} [IsProbabilityMeasure q] {m : ℕ} {g : I → List A}
    (block : MeasurePreserving g q (draw p m)) (k : ℕ) :
    MeasurePreserving (List.flatMap g) (draw q k) (draw p (k*m)) := by
  induction k with
  | zero =>
    rw [zero_mul]
    refine ⟨measurable_of_countable _,?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs,draw,draw,
      Measure.map_apply (meas_chunk _) ((measurable_of_countable _) hs),
      Measure.map_apply (meas_chunk _) hs]
    by_cases h : [] ∈ s <;> simp [Set.preimage,chunk,h]
  | succ k ih =>
    have h := (split_draw p m (k*m)).comp (block.prod ih)
    rw [Nat.succ_mul,add_comm _ m,draw_cons]
    refine ⟨measurable_of_countable _,?_⟩
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    exact h.map_eq

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem substituted (f : A → X → X) (g : I → List A) (u : List I) :
    branch (fun i => branch f (g i)) u = branch f (u.flatMap g) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    funext x
    rw [List.flatMap_cons,branch_append,branch,Function.comp_apply,ih]

end CutOverlaps.History.Junction.ReturnPlane
end
