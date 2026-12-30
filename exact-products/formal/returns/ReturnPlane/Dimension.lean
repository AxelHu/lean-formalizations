import ReturnPlane.RankOne
import ReturnPlane.Renewal
import ReturnPlane.Time
import ReturnPlane.Words

/-! # Dimension in terms of the original products -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace AffineReturn

variable {A X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Operator norm of the linear part, independent of the translation. -/
def speed (T : X →ᵃ[ℝ] Y) := ‖T.linear.toContinuousLinearMap‖

lemma speed_nn (T : X →ᵃ[ℝ] Y) : 0 ≤ speed T := norm_nonneg _

lemma speeds (T : X →ᵃ[ℝ] Y) (x y : X) : dist (T x) (T y) ≤ speed T * dist x y := by
  have h := T.linear.toContinuousLinearMap.le_opNorm (x-y)
  change ‖T.linear (x-y)‖ ≤ speed T * ‖x-y‖ at h
  rwa [dist_eq_norm,dist_eq_norm,← (show T.linear (x-y) = T x - T y from T.linearMap_vsub x y)]

lemma sharp (T : X →ᵃ[ℝ] Y) {a : ℝ} (nn : 0 ≤ a)
    (bound : ∀ x y, dist (T x) (T y) ≤ a * dist x y) : speed T ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ nn
  intro x
  have e := bound x 0
  rw [dist_eq_norm,dist_zero_right,
    ← (show T.linear (x-0) = T x - T 0 from T.linearMap_vsub x 0),sub_zero] at e
  exact e

lemma speed_pos {T : X →ᵃ[ℝ] Y} {x y : X} (h : T x ≠ T y) : 0 < speed T :=
  pos_of_mul_pos_left ((dist_pos.mpr h).trans_le (speeds _ _ _)) dist_nonneg

/-- Cancel the nonzero Lipschitz constant of the marker. -/
lemma compare {b : X →ᵃ[ℝ] Y} {T : X →ᵃ[ℝ] X} {a : ℝ} {x y : X}
    (h : b x ≠ b y) (p : 0 < a)
    (recover : ∀ u v, dist (b (T u)) (b (T v)) = a * dist (b u) (b v)) :
    a ≤ speed T := by
  apply le_of_mul_le_mul_left _ (speed_pos h)
  apply (le_div_iff₀ p).mp
  apply sharp b (div_nonneg (mul_nonneg (speed_nn _) (speed_nn _)) p.le)
  intro u v
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm _ a,← recover,mul_assoc]
  exact (speeds b _ _).trans (mul_le_mul_of_nonneg_left (speeds T _ _) (speed_nn b))

variable (f : A → X →ᵃ[ℝ] X)

def deficit (w : List A) := -Real.log (speed (word f w))

theorem deficit_increasing (live : ∀ u, ∃ z t, word f u z ≠ word f u t)
    (lip : ∀ i, LipschitzWith 1 (f i)) (u v : List A) :
    deficit f u ≤ deficit f (u ++ v) := by
  obtain ⟨x,y,h⟩ := live (u ++ v)
  apply neg_le_neg
  apply Real.log_le_log (speed_pos h)
  apply sharp _ (speed_nn _)
  intro z t
  have e (w) : word f (u ++ v) w = word f u (branch (maps f) v w) := by
    rw [word_eq,branch_append,word_eq]
  rw [e,e]
  apply (speeds _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (speed_nn _)
  simpa only [NNReal.coe_one,one_mul] using
    (branch_lip (f := maps f) lip v).dist_le_mul z t

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : A → X → X} {b : X → Y} {c : Y → X} {L : List A → ℝ}

omit [MetricSpace X] in
theorem scaled_emit
    (scale : ∀ u z t, dist (run f b c u z) (run f b c u t) = Real.exp (-L u) * dist z t)
    (w : List (List A)) (x y : X) :
    dist (b (branch (alphabet f b c) (emit w) x)) (b (branch (alphabet f b c) (emit w) y)) =
      Real.exp (-bill L w) * dist (b x) (b y) := by
  rw [emit_act f b c,emit_act f b c]
  induction w with
  | nil => simp [bill,branch]
  | cons i w ih =>
    rw [branch,Function.comp_apply,Function.comp_apply,scale,ih,bill_cons,neg_add,Real.exp_add,
      mul_assoc]

theorem through_marker
    (l : ∀ i, LipschitzWith 1 (f i)) (lc : LipschitzWith 1 c) (lb : LipschitzWith 1 b)
    (scale : ∀ u z t, dist (run f b c u z) (run f b c u t) = Real.exp (-L u) * dist z t)
    (i : List A) (w : List (List A)) (x y : X) :
    dist (branch (alphabet f b c) (emit (i::w)) x) (branch (alphabet f b c) (emit (i::w)) y) ≤
       Real.exp (-bill L w) * dist x y := by
  have e (a) : branch (alphabet f b c) (emit (i::w)) a =
      (branch f i ∘ c) (b (branch (alphabet f b c) (emit w) a)) := by
    rw [emit,branch_append,branch_map]
    rfl
  rw [e,e]
  refine ((branch_lip l i).comp lc).dist_le_mul _ _ |>.trans ?_
  rw [scaled_emit scale]
  simp only [one_mul,NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [NNReal.coe_one,one_mul] using lb.dist_le_mul x y

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace AffineReturn

variable {A X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : A → X →ᵃ[ℝ] X} {q : ℝ≥0} {x y : X}

lemma packed (f : A → X →ᵃ[ℝ] X) (v : List A) (len : 0 < v.length)
    (w : List (List (Other v))) (z : X) :
    word f ((Other.runs v len).print w) z =
    branch (alphabet (maps (rest f v)) (down (word f v)) (up (word f v))) (emit w) z := by
  rw [← letters_eq,compiled,substituted,word_eq]
  rfl

variable [Finite A] [FiniteDimensional ℝ X]

/-- Two products of return ratios bound the actual operator norm.
Their logarithms differ by just the loss of the first return. -/
theorem comparison (v : List A) (len : 0 < v.length)
    (rank : Module.finrank ℝ (word f v).linear.range = 1)
    (nocut : ∀ u, ∃ z t, word f u z ≠ word f u t)
    (hq : q < 1) (lf : ∀ i, LipschitzWith q (f i)) (sep : word f v x ≠ word f v y) :
    (∀ u, 0 < expense f v x y u) ∧
      (Other.runs v len).charged (deficit f) (expense f v x y) 0 := by
  let B := word f v
  let a := rest f v
  let L := expense f v x y
  have lr (i : Other v) : LipschitzWith q (a i) :=
    word_lip hq lf (i.property.1.symm ▸ len)
  have lp := word_lip hq lf len
  obtain ⟨g,_,r,act⟩ := present rank (all_live nocut v) hq lp lr sep
  have eq (i) : L i = -Real.log (g.r i) := by rw [r]; rfl
  have sim (i z t) : dist (run (maps a) (down B) (up B) i z)
      (run (maps a) (down B) (up B) i t) = Real.exp (-L i) * dist z t := by
    have e (w) : run (maps a) (down B) (up B) i w = g.f i w := (act i w).symm
    rw [e,e,eq,neg_neg,Real.exp_log (g.pos i)]
    apply g.similarity
  refine ⟨fun i => ?_,?_⟩
  · change 0 < L i
    rw [eq]
    exact neg_pos.mpr (Real.log_neg (g.pos i) (g.small i))
  intro u w
  let T := word f ((Other.runs v len).print (u::w))
  have lower : Real.exp (-bill L (u::w)) ≤ speed T := by
    apply compare (b := down B) (down_diff sep) (Real.exp_pos _)
    intro z t
    dsimp only [T]
    rw [packed,packed]
    exact scaled_emit sim _ z t
  have upper : speed T ≤ Real.exp (-bill L w) := by
    apply sharp _ (Real.exp_pos _).le
    intro z t
    dsimp only [T]
    rw [packed,packed]
    exact through_marker (f := maps a) (fun i => (lr i).weaken hq.le)
      (up_isometry B).lipschitz ((down_lip lp).weaken hq.le) sim u w z t
  have e := Real.log_le_log ((Real.exp_pos _).trans_le lower) upper
  have b := Real.log_le_log (Real.exp_pos _) lower
  rw [Real.log_exp] at e b
  change bill L w ≤ -Real.log (speed T) ∧ -Real.log (speed T) ≤ bill L (u::w) + 0
  constructor <;> linarith only [e,b]

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

namespace AffineReturn

variable {A X : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {p : Measure A} [IsProbabilityMeasure p] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : A → X →ᵃ[ℝ] X} {q : ℝ≥0}

/-- The dimension formula for minimum positive rank one, entirely
in original variables. The linear decay exponent is measured almost
surely at all integer times. No finite moment is assumed for returns. -/
theorem dimension (pos : ∀ i, p {i} ≠ 0)
    (hq : q < 1) (lf : ∀ i, LipschitzWith q (f i))
    (full : affineSpan ℝ μ.support = ⊤)
    (stat : μ = Measure.sum fun i => p {i} • μ.map (f i))
    (nocut : ∀ u, ∃ z t, word f u z ≠ word f u t)
    (one : ∃ v : List A, 0 < v.length ∧ Module.finrank ℝ (word f v).linear.range = 1) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => positionEntropy p (maps f) n / n) atTop (𝓝 h) ∧
      ((∃ χ : ℝ, 0 < χ ∧
          (∀ᵐ x ∂independent p, Tendsto (fun n : ℕ =>
            -Real.log ‖(word f (chunk n x)).linear.toContinuousLinearMap‖ / n) atTop (𝓝 χ)) ∧
          Ball.Hausdorff μ (min 1 (h/χ))) ∨
       ((∀ᵐ x ∂independent p, Tendsto (fun n : ℕ =>
          -Real.log ‖(word f (chunk n x)).linear.toContinuousLinearMap‖ / n) atTop atTop) ∧
          Ball.Hausdorff μ 0)) := by
  obtain ⟨v,len,rank⟩ := one
  obtain ⟨x,y,sep⟩ := nocut v
  let d := Other.model v p pos
  let L := expense f v x y
  have cost := comparison v len rank nocut hq lf sep
  obtain ⟨i,m⟩ := Other.printed_mean v p pos len
  have a : 0 < (v.length:ℝ) / d.chance := div_pos (by positivity) d.chance_pos
  have r := (Other.runs v len).cost_rate (Other.printed_law v p pos len) i m a
    (deficit_increasing f nocut (fun j => (lf j).weaken hq.le))
    (fun j => (cost.1 j).le) cost.2
  obtain ⟨h,rate,s,t⟩ := minimal_one p pos v len rank nocut hq lf sep full stat
  refine ⟨h,rate,?_⟩
  by_cases finite : Integrable L d.law
  · have val : 0 < ∫ i, L i ∂d.law := by
      refine lt_of_le_of_ne (integral_nonneg (fun j => (cost.1 j).le)) ?_
      intro zero
      have e := (integral_eq_zero_iff_of_nonneg (fun j => (cost.1 j).le) finite).mp zero.symm
      obtain ⟨u,hu⟩ := e.exists
      exact (cost.1 u).ne' hu
    left
    refine ⟨_,div_pos val a,r.1 finite,?_⟩
    have chance : (draw p v.length).real {v} = d.chance := by
      rw [Measure.real,draw_atom]
      exact (Other.chance v p pos).symm
    have u := s finite
    rw [chance] at u
    rw [show ∀ b : ℝ, b / ((v.length:ℝ) / d.chance) = d.chance / v.length * b from by
      intro b
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring]
    exact u
  exact Or.inr ⟨r.2 finite,t finite⟩

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end
