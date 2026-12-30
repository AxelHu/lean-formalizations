import ReturnPlane.Names
import Mathlib.Analysis.Normed.Affine.Isometry
import CutOverlaps.JunctionVisits
import ReturnPlane.Renewal
import ReturnPlane.Collapse

/-! # From a rank-one affine image to a countable family on a line -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace AffineReturn

variable {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Coordinates in the direction of the image of the marker. -/
abbrev Space (B : X →ᵃ[ℝ] X) := ↥B.linear.range

def down (B : X →ᵃ[ℝ] X) : X →ᵃ[ℝ] Space B := B.linear.rangeRestrict.toAffineMap

def up (B : X →ᵃ[ℝ] X) : Space B →ᵃ[ℝ] X :=
  (AffineEquiv.constVAdd ℝ X (B 0)).toAffineMap.comp B.linear.range.subtype.toAffineMap

theorem split (B : X →ᵃ[ℝ] X) (x : X) : up B (down B x) = B x := by
  change B 0 + B.linear x = B x
  rw [add_comm]
  exact (congrFun B.decomp x).symm

theorem down_onto (B : X →ᵃ[ℝ] X) : Function.Surjective (down B) :=
  LinearMap.range_eq_top.mp B.linear.range_rangeRestrict

theorem up_isometry (B : X →ᵃ[ℝ] X) : Isometry (up B) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (B 0 + (x:X)) (B 0 + (y:X)) = _
  exact dist_add_left _ _ _

theorem down_lip {B : X →ᵃ[ℝ] X} {q : ℝ≥0} (l : LipschitzWith q B) :
    LipschitzWith q (down B) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [← (up_isometry B).dist_eq,split,split]
  exact l.dist_le_mul x y

def word (f : A → X →ᵃ[ℝ] X) : List A → X →ᵃ[ℝ] X
  | [] => AffineMap.id ℝ X
  | i :: u => (f i).comp (word f u)

def maps (f : A → X →ᵃ[ℝ] X) := fun i => ⇑(f i)

theorem word_eq (f : A → X →ᵃ[ℝ] X) (u : List A) (x : X) :
    word f u x = branch (maps f) u x := by
  induction u with
  | nil => rfl
  | cons i u ih => exact congrArg (f i) ih

def action (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (u : List A) :
    Space B →ᵃ[ℝ] Space B := (down B).comp ((word f u).comp (up B))

theorem action_eq (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (u : List A) (y : Space B) :
    action B f u y = down B (branch (maps f) u (up B y)) := by
  exact congrArg (down B) (word_eq f u _)

def letters (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) : Option A → X →ᵃ[ℝ] X
  | none => B
  | some i => f i

theorem letters_eq (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) :
    maps (letters B f) = alphabet (maps f) (down B) (up B) := by
  funext i x
  cases i with
  | none => exact (split B x).symm
  | some i => rfl

theorem sandwich (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (u : List A) (x : X) :
    word (letters B f) (none :: (u.map some ++ [none])) x =
      up B (action B f u (down B x)) := by
  rw [word_eq,letters_eq,action_eq]
  change up B (down B (branch _ (u.map some ++ [none]) x)) = _
  rw [branch_append,branch_map]
  rfl

/-- Nonconstancy is checked on the actual original products. -/
theorem rank_stays {B : X →ᵃ[ℝ] X} {f : A → X →ᵃ[ℝ] X}
    (nocut : ∀ w, ∃ x y, word (letters B f) w x ≠ word (letters B f) w y)
    (u : List A) : ∃ a b, action B f u a ≠ action B f u b := by
  obtain ⟨x,y,h⟩ := nocut (none :: (u.map some ++ [none]))
  rw [sandwich,sandwich] at h
  exact ⟨down B x,down B y,fun e => h (congrArg (up B) e)⟩

/-- The slope does not depend on coordinates in the return plane. -/
def slope (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (x y : X) (u : List A) :=
  dist (B (word f u (B x))) (B (word f u (B y))) / dist (B x) (B y)

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace AffineReturn

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem similarity (T : E →ᵃ[ℝ] E) (dim : Module.finrank ℝ E = 1)
    (nonconst : ∃ a b, T a ≠ T b) :
    ∃ (r : ℝ) (U : E ≃ₗᵢ[ℝ] E), 0 < r ∧ ∀ x, T x = T 0 + r • U x := by
  obtain ⟨a,b,h⟩ := nonconst
  have nz := sub_ne_zero.mpr (mt (congrArg T) h)
  obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one dim nz (T.linear (a-b))
  have ne : s ≠ 0 := by
    have e : T.linear (a-b) = T a - T b := T.linearMap_vsub a b
    intro z
    rw [z,zero_smul,e] at hs
    exact sub_ne_zero.mpr h hs.symm
  have e (x : E) : T x = T 0 + s • x := by
    have t : T.linear x = s • x := by
      obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one dim nz x
      rw [map_smul,← hs,smul_comm]
    exact (congrFun T.decomp x).trans (show T.linear x + T 0 = _ by rw [t,add_comm])
  rcases ne.lt_or_gt with sl | sl
  · refine ⟨-s,LinearIsometryEquiv.neg ℝ,neg_pos.mpr sl,fun x => ?_⟩
    change T x = T 0 + (-s) • (-x)
    rw [e x,neg_smul,smul_neg,neg_neg]
  exact ⟨s,LinearIsometryEquiv.refl ℝ E,sl,e⟩

theorem oneline (T : E →ᵃ[ℝ] E) (dim : Module.finrank ℝ E = 1)
    (nonconst : ∃ a b, T a ≠ T b) {r : ℝ} {x y : E} (xy : x ≠ y)
    (rate : r = dist (T x) (T y) / dist x y) :
    0 < r ∧ ∃ U : E ≃ₗᵢ[ℝ] E, ∀ z, T z = T 0 + r • U z := by
  obtain ⟨s,U,p,e⟩ := similarity T dim nonconst
  have same : r = s := by
    rw [rate,e x,e y,dist_add_left,dist_smul₀,Real.norm_of_nonneg p.le,
      U.isometry.dist_eq,mul_div_cancel_right₀ _ (dist_ne_zero.mpr xy)]
  exact same.symm ▸ (show 0 < s ∧ ∃ V : E ≃ₗᵢ[ℝ] E, ∀ z, T z = T 0 + s • V z from
    ⟨p,U,e⟩)

end

variable {A X : Type*} [MetricSpace X]

/-- Uniform boundedness of all words in a finite contracting family,
including the empty family. -/
theorem bounded_words [Finite A] {f : A → X → X} {q : ℝ≥0}
    (lt : q < 1) (lip : ∀ i, LipschitzWith q (f i)) (z : X) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : List A, dist (branch f w z) z ≤ R := by
  obtain ⟨L,h⟩ := (Set.finite_range (fun i => dist (f i z) z)).bddAbove
  let K := |L| + 1
  have room : 0 < 1 - (q:ℝ) := sub_pos.mpr (by exact_mod_cast lt)
  let R := K/(1-q)
  have p : 0 < R := div_pos (by unfold K; positivity) room
  refine ⟨R,p,?_⟩
  intro w
  induction w with
  | nil => simpa [branch] using p.le
  | cons i w ih =>
    have e : (q:ℝ) * R + K = R := by
      have eq := div_mul_cancel₀ K room.ne'
      unfold R
      linarith only [eq]
    have b : dist (f i z) z ≤ K := (h ⟨i,rfl⟩).trans ((le_abs_self L).trans
      (le_add_of_nonneg_right zero_le_one))
    exact (dist_triangle _ (f i z) z).trans ((add_le_add
      (((lip i).dist_le_mul (branch f w z) z).trans
        (mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg q))) b).trans_eq e)

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open UniformMaps

namespace AffineReturn

variable {A X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {B : X →ᵃ[ℝ] X} {f : A → X →ᵃ[ℝ] X}
    {q : ℝ≥0} {x y : X}

theorem projected_dist (B : X →ᵃ[ℝ] X) (a b : X) :
    dist (down B a) (down B b) = dist (B a) (B b) := by
  rw [← (up_isometry B).dist_eq,split,split]

theorem slope_eq (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (x y : X) (u : List A) :
    slope B f x y u = dist (action B f u (down B x)) (action B f u (down B y)) /
      dist (down B x) (down B y) := by
  change slope B f x y u = dist (down B (word f u (up B (down B x))))
    (down B (word f u (up B (down B y)))) / _
  rw [projected_dist,projected_dist,split,split]
  rfl

theorem slope_bounded (hq : q < 1) (lb : LipschitzWith q B)
    (lf : ∀ i, LipschitzWith q (f i)) (h : B x ≠ B y) (u : List A) :
    slope B f x y u ≤ q := by
  have lip : LipschitzWith 1 (word f u) := by
    rw [show ⇑(word f u) = branch (maps f) u from funext (word_eq f u)]
    exact branch_lip (fun i => (lf i).weaken hq.le) _
  rw [slope,div_le_iff₀ (dist_pos.mpr h)]
  refine (lb.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul (B x) (B y)

theorem down_diff (h : B x ≠ B y) : down B x ≠ down B y := by
  intro e
  apply h
  rw [← split B x, ← split B y, e]

/-- Obtain the complete similarity input on the direction of the
rank-one image from the original finite affine system. -/
theorem present [Finite A] (rank : Module.finrank ℝ (Space B) = 1)
    (nocut : ∀ v, ∃ z t, word (letters B f) v z ≠ word (letters B f) v t)
    (hq : q < 1) (lb : LipschitzWith q B) (lf : ∀ i, LipschitzWith q (f i))
    (h : B x ≠ B y) :
    ∃ g : SimInput (List A) (Space B), Uniform g ∧ g.r = slope B f x y ∧
      ∀ u z, g.f u z = down B (branch (maps f) u (up B z)) := by
  have data (u : List A) :=
    oneline (action B f u) rank (rank_stays nocut u) (down_diff h) (slope_eq B f x y u)
  choose U hu using fun u => (data u).2
  have lt (u) := slope_bounded hq lb lf h u
  have l : (q:ℝ) < 1 := by exact_mod_cast hq
  let g : SimInput (List A) (Space B) :=
    { b := fun u => action B f u 0
      r := slope B f x y
      U := U
      pos := fun u => (data u).1
      small := fun u => (lt u).trans_lt l }
  refine ⟨g,?_,rfl,fun u z => ?_⟩
  · let z := up B 0
    obtain ⟨R,r,v⟩ := bounded_words (f := maps f) hq lf z
    have p : 0 < (q:ℝ) := (data []).1.trans_le (lt [])
    refine ⟨q,R + ‖down B z‖,p,l,add_pos_of_pos_of_nonneg r (norm_nonneg _),lt,fun u => ?_⟩
    change ‖action B f u 0‖ ≤ _
    rw [action_eq,←dist_zero_right]
    refine (dist_triangle _ (down B z) 0).trans (add_le_add ?_ (dist_zero_right _).le)
    have a := ((down_lip lb).weaken hq.le).dist_le_mul (branch (maps f) u z) z
    simp only [NNReal.coe_one,one_mul] at a
    exact a.trans (v u)
  change action B f u 0 + slope B f x y u • U u z = _
  rw [←hu,action_eq]

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open UniformMaps
namespace AffineReturn

variable {A X : Type*} [Finite A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {B : X →ᵃ[ℝ] X} {f : A → X →ᵃ[ℝ] X} {μ : Measure X} [IsProbabilityMeasure μ]
    {q : ℝ≥0} {x y : X} (d : Blocks A)

omit [Finite A] [FiniteDimensional ℝ X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem at_mark
    (stat : μ = Measure.sum fun i => d.raw {i} • μ.map (maps (letters B f) i)) :
    μ = d.t • μ.map (up B ∘ down B) +
      Measure.sum fun i => d.p i • μ.map (f i) := by
  rw [letters_eq] at stat
  apply stat.trans
  ext s hs
  rw [Measure.sum_apply _ hs,cases_sum,Measure.add_apply,Measure.sum_apply _ hs]
  simp only [Blocks.raw_atom,Blocks.prob,alphabet,maps]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : X →ᵃ[ℝ] E} {c : E → X}

private theorem joint
    (l : ∀ i, LipschitzWith 1 (maps f i)) (lc : LipschitzWith 1 c) (lb : LipschitzWith 1 b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (maps f i))
    (g : SimInput (List A) E) (u : Uniform g)
    (act : ∀ w y, g.f w y = b (branch (maps f) w (c y)))
    (rank : Module.finrank ℝ E = 1) (h : b x ≠ b y) (full : affineSpan ℝ μ.support = ⊤) :
    (Integrable (fun w => -Real.log (g.r w)) d.law →
      ∃ H : ℝ, Tendsto (fun n : ℕ => positionEntropy d.raw (alphabet (maps f) b c) n / n)
          atTop (𝓝 H) ∧
        Ball.Hausdorff μ (min 1 (H / (d.chance * ∫ w, -Real.log (g.r w) ∂d.law)))) ∧
    (¬ Integrable (fun w => -Real.log (g.r w)) d.law → Ball.Hausdorff μ 0) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  refine ⟨fun i => d.original l lc lb stat g u act i rank ?_,
    fun a => d.original_infinite l lc lb stat g u act a⟩
  rintro ⟨z,hz⟩
  have point (v : List (List A)) : points g.f v z = z := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      change g.f i (points g.f v z) = z
      rw [ih,hz]
  have same (w) : g.Y w = z := by
    have lim := UniformMaps.limit u w z
    simp only [point] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  have mb := lb.continuous.measurable
  have proj := law_eq (f := maps f) d (fun i => (l i).continuous.measurable)
    lc.continuous.measurable mb stat g u act
  have a : ∀ᵐ t ∂μ, b t = z := by
    apply ae_of_ae_map mb.aemeasurable (p := fun v => v = z)
    rw [proj]
    apply (ae_map_iff (UniformMaps.measurable u).aemeasurable (measurableSet_singleton z)).mpr
    exact ae_of_all _ same
  have s : EqOn ⇑(b) ⇑(AffineMap.const ℝ X z) μ.support :=
    fun t ht => Measure.support_subset_of_isClosed
      (isClosed_eq lb.continuous continuous_const) a ht
  apply h
  rw [AffineMap.ext_on full s]
  rfl

end

def loss (B : X →ᵃ[ℝ] X) (f : A → X →ᵃ[ℝ] X) (x y : X) (w : List A) :=
  -Real.log (slope B f x y w)

/-- The finite block alphabet is written as one marked map and
the unmarked maps. Only original products occur in the entropy.
The cost uses the ratio of two distances for any separating pair. -/
theorem rank_one (rank : Module.finrank ℝ B.linear.range = 1)
    (nocut : ∀ v, ∃ z t, word (letters B f) v z ≠ word (letters B f) v t)
    (hq : q < 1) (lb : LipschitzWith q B) (lf : ∀ i, LipschitzWith q (f i))
    (h : B x ≠ B y) (full : affineSpan ℝ μ.support = ⊤)
    (stat : μ = Measure.sum fun i => d.raw {i} • μ.map (maps (letters B f) i)) :
    (Integrable (loss B f x y) d.law →
      ∃ h : ℝ, Tendsto (fun n : ℕ => positionEntropy d.raw (maps (letters B f)) n / n)
          atTop (𝓝 h) ∧
        Ball.Hausdorff μ (min 1 (h / (d.chance * ∫ w, loss B f x y w ∂d.law)))) ∧
    (¬ Integrable (loss B f x y) d.law → Ball.Hausdorff μ 0) := by
  obtain ⟨g,u,r,act⟩ := present rank nocut hq lb lf h
  have e : (fun w => -Real.log (g.r w)) = loss B f x y := by rw [r]; rfl
  have l : ∀ i, LipschitzWith 1 (maps f i) := fun i => (lf i).weaken hq.le
  have b := (down_lip lb).weaken hq.le
  have c := (up_isometry B).lipschitz
  have stat' := at_mark d stat
  rw [letters_eq,← e]
  exact joint d l c b stat' g u act rank (down_diff h) full

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end
