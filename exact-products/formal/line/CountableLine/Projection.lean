import CountableLine.ArcLists
import CountableLine.Observations
import CutOverlaps.JunctionTestBudget

/-! Coordinates on the observed sample. The translation is read
at the chosen origin o and the linear columns are restricted to the
actual carrier direction. Only the fixed part uses centered values. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

def center (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (i : A) :=
  e (S.f i o - o)

def fixed [Nonempty A] (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K)
    (o : E) (F : Plane K) (w : Ω → Word A n) (j : K) (x : Ω) :=
  Record.fixed (Contact.marker S e) (center S e o) F n j (extend (w x))

variable [FiniteDimensional ℝ E]

def column (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (v : List A) : Option K → Space K
  | none => e (Flight.place S W o v)
  | some j => e (Flight.action S p W v (e.symm (EuclideanSpace.single j 1)))

def moving (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K)
    (w : Ω → Word A n) (i : K × Option K) (x : Ω) :=
  Orbit.active F (column S p W e o (List.ofFn (w x)) i.2) i.1

end CutOverlaps.History.Junction.Ledger
end

/-! The records on the two-sided shift read exactly the centered
translations and the linear maps of the original similarities. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

theorem affine_at (i : A) (z : E) :
    Affine.letter (RatioMark.linear (Contact.marker S e)) (center S e o) i (e (z-o)) =
      e (S.f i z - o) := by
  change e (S.f i o - o) + e ((S.f i).linear (e.symm (e (z-o)))) = _
  rw [e.symm_apply_apply,←map_add]
  have h : (S.f i).linear (z-o) = S.f i z - S.f i o := S.word_linear [i] z o
  rw [h,add_comm,sub_add_sub_cancel]

theorem affine_read (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K)
    (o z : E) (x : Path A) (n : ℕ) :
    multiply (Affine.letter (RatioMark.linear (Contact.marker S e)) (center S e o)) n x (e (z-o)) =
      e (points S.f (List.ofFn (block 0 n x)) z - o) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have last : block 0 (n+1) x (Fin.last n) = x n := by simp [MobiusOverlaps.Cuts.block]
    let f := Affine.letter (RatioMark.linear (Contact.marker S e)) (center S e o)
    change multiply f n x (f (x n) (e (z-o))) = _
    unfold f
    rw [affine_at,ih,List.ofFn_succ',List.concat_eq_append,last,points,points,move_append]
    rfl

variable [Nonempty A]

theorem ratio_mark (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (v : Word A n) :
    (multiply (Contact.marker S e) n (extend v)).ratio = Trip.factor S.ρ (List.ofFn v) := by
  rw [←Shuffle.product_path,read_extend,Shuffle.ratio]
  rfl

theorem center_mark (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (v : Word A n) :
    Natural.B (Contact.marker S e) (center S e o) n (extend v) =
      e (points S.f (List.ofFn v) o - o) := by
  have h := affine_read S e o o (extend v) n
  rw [read_extend,sub_self,map_zero] at h
  exact h

theorem linear_mark (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (z : E) (v : Word A n) :
    multiply (RatioMark.linear (Contact.marker S e)) n (extend v) (e z) =
      e ((Trip.product S.f (List.ofFn v)).linear z) := by
  have h := affine_read S e 0 z (extend v) n
  have r := center_mark S e 0 v
  rw [Natural.B] at r
  rw [read_extend,sub_zero,Affine.action,r,sub_zero,sub_zero] at h
  rw [←eq_sub_iff_add_eq'] at h
  have a := S.word_linear (List.ofFn v) z 0
  rw [sub_zero] at a
  rw [a,map_sub,h]

end CutOverlaps.History.Junction.Ledger
end

/-! Reading the block summaries on an arbitrary sample fixes the
exact likeness ratio and all the fixed linear components. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable [Nonempty A] {D : Finset (Word A a)} {v z : Word A (t*a)}

theorem ratio_of_summary
    (h : summary (Contact.marker S e) D v = summary (Contact.marker S e) D z) :
    Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn z) := by
  rw [←ratio_mark S e,←ratio_mark S e,slot_ratio h t le_rfl]

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] in
theorem discard_projection (sub : ArcTest.chart e W ≤ F) (x : E) :
    perpendicular F (e (Similarities.proj W x)) = perpendicular F (e x) := by
  rw [Similarities.proj,Submodule.starProjection_orthogonal_val,map_sub,map_sub,
    kills F (sub (ArcTest.chart_mem.mpr (W.starProjection_apply_mem x))), sub_zero]

theorem action_of_summary (sub : ArcTest.chart e W ≤ F)
    (inv : invariant (Contact.marker S e) F) (still : Still (Contact.marker S e) F)
    (h : summary (Contact.marker S e) D v = summary (Contact.marker S e) D z)
    (p : Law A) (x : E) :
    perpendicular F (e (Flight.action S p W (List.ofFn v) x)) =
      perpendicular F (e (Flight.action S p W (List.ofFn z) x)) := by
  let u := (S.carrier p).direction.starProjection x
  have eq := slot_action inv still h (e u)
  rw [linear_mark,linear_mark] at eq
  change perpendicular F (e (Similarities.proj W ((Trip.factor S.ρ (List.ofFn v))⁻¹ •
    (Trip.product S.f (List.ofFn v)).linear u))) =
    perpendicular F (e (Similarities.proj W ((Trip.factor S.ρ (List.ofFn z))⁻¹ •
    (Trip.product S.f (List.ofFn z)).linear u)))
  rw [discard_projection sub,discard_projection sub,map_smul,map_smul,map_smul,map_smul,
    ratio_of_summary h,eq]

theorem fixed_formula {w : Ω → Word A n} (sub : ArcTest.chart e W ≤ F) (j : K) (x : Ω) :
    fixed S e o F w j x =
      perpendicular F (e (Flight.place S W o (List.ofFn (w x)))) j -
        perpendicular F ((Trip.factor S.ρ (List.ofFn (w x)))⁻¹ • e o) j := by
  rw [fixed,Record.fixed,Record.displacement,ratio_mark,center_mark,map_sub,smul_sub,
    map_sub,Flight.place,map_smul,map_smul,map_smul,map_smul,discard_projection sub]
  rfl

theorem fixed_diff {w : Ω → Word A n} (sub : ArcTest.chart e W ≤ F) {x y : Ω}
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y))) (j : K) :
    fixed S e o F w j x - fixed S e o F w j y =
      perpendicular F (e (Flight.place S W o (List.ofFn (w x)))) j -
      perpendicular F (e (Flight.place S W o (List.ofFn (w y)))) j := by
  rw [fixed_formula sub,fixed_formula sub,same,sub_sub_sub_cancel_right]

end CutOverlaps.History.Junction.Ledger
end

/-! Changing the origin of the normalized translation costs
only an additive constant. The linear columns have norm at most
one even after restriction to the affine carrier. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable [FiniteDimensional ℝ E] {u v : Word A n}

theorem origin_bound (S : Similarities A E) (W : Submodule ℝ E) (o : E) (v : List A) :
    dist (Flight.place S W o v) (S.offset W v) ≤ ‖o‖ := by
  have pos := Trip.factor_pos S.pos v
  rw [Flight.place,Similarities.offset,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pos).le,
    inv_mul_le_iff₀ pos,dist_eq_norm,←map_sub]
  refine (Similarities.projection_bound _ _).trans ?_
  rw [←dist_eq_norm,S.multiply,dist_zero_right]

omit [MeasurableSpace E] in
theorem offsets_near {x y : E} (eq : Junction.Mesh.key 0 x = Junction.Mesh.key 0 y) :
    dist x y ≤ 2 * Junction.Mesh.width E := by
  have a := Junction.Mesh.close 0 x
  have b := Junction.Mesh.close 0 y
  rw [eq] at a
  rw [dist_comm] at b
  simp only [neg_zero,Real.exp_zero,mul_one] at a b
  exact (dist_triangle x _ y).trans ((add_le_add a b).trans_eq (two_mul _).symm)

theorem origin_distance (h : natural S W u = natural S W v) (o : E) :
    dist (Flight.place S W o (List.ofFn u)) (Flight.place S W o (List.ofFn v)) ≤
      2 * (‖o‖ + Junction.Mesh.width E) := by
  have a := origin_bound S W o (List.ofFn u)
  have b := origin_bound S W o (List.ofFn v)
  rw [dist_comm] at b
  have d := offsets_near (natural_iff.mp h).2
  refine (dist_triangle _ _ _).trans ((add_le_add a ((dist_triangle _ _ _).trans
    (add_le_add d b))).trans ?_)
  linarith

theorem turn_norm (S : Similarities A E) (v : List A) (x : E) :
    ‖Flight.turn S v x‖ = ‖x‖ := by
  have pos := Trip.factor_pos S.pos v
  change ‖(Trip.factor S.ρ v)⁻¹ • (Trip.product S.f v).linear x‖ = _
  rw [norm_smul,S.word_norm,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel_left₀ pos.ne']

theorem action_norm (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (v : List A) (x : E) :
    ‖Flight.action S p W v x‖ ≤ ‖x‖ := by
  rw [Flight.action,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  refine (Similarities.projection_bound _ _).trans ?_
  rw [turn_norm]
  exact (S.carrier p).direction.norm_starProjection_apply_le _

theorem column_norm (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (v : List A) (j : K) :
    ‖column S p W e o v (some j)‖ ≤ 1 := by
  rw [column,e.norm_map]
  refine (action_norm _ _ _ _ _).trans_eq ?_
  rw [e.symm.norm_map]
  exact (PiLp.norm_single 2 (fun _ : K => ℝ) j (1:ℝ)).trans norm_one

end CutOverlaps.History.Junction.Ledger
end

/-! All moving and fixed readings lie in a bounded box on
each natural cell, uniformly in the total length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable [FiniteDimensional ℝ E] {u v : Word A n}

def boxSize (o : E) := 4 * (‖o‖ + Junction.Mesh.width E + 1)

omit [MeasurableSpace E] in
theorem enough (o : E) : ∃ r : ℕ, boxSize o ≤ (4:ℝ)^r :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).eventually
    (eventually_ge_atTop (boxSize o))).exists

def reserve (o : E) := Nat.find (enough o)

omit [MeasurableSpace E] in
theorem enough_room (o : E) : 4 * (‖o‖ + Junction.Mesh.width E + 1) ≤ (4:ℝ)^reserve o :=
  Nat.find_spec (enough o)

theorem active_distance (F : Plane K) (x y : Space K) (j : K) :
    |Orbit.active F x j - Orbit.active F y j| ≤ 2 * dist x y := by
  have le := PiLp.dist_apply_le x y j
  rw [Real.dist_eq] at le
  change |(x j - perpendicular F x j) - (y j - perpendicular F y j)| ≤ _
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add le (Record.bounded F x y j))

theorem column_distance (p : Law A) (e : E ≃ₗᵢ[ℝ] Space K) (o : E)
    (h : natural S W u = natural S W v) (j : Option K) :
    2 * dist (column S p W e o (List.ofFn u) j) (column S p W e o (List.ofFn v) j) ≤
      4^reserve o := by
  have r := enough_room o
  cases j with
  | none =>
    rw [column,column,e.isometry.dist_eq]
    linarith only [r,origin_distance h o]
  | some j =>
    rw [dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    linarith only [r,Junction.Mesh.width_pos E,norm_nonneg o,
      column_norm S p W e o (List.ofFn u) j,column_norm S p W e o (List.ofFn v) j]

variable [Nonempty A] {w : Ω → Word A n}

theorem boxes (sub : ArcTest.chart e W ≤ F) (p : Law A) (o : E) {x y : Ω}
    (h : natural S W (w y) = natural S W (w x)) :
    (∀ j, |moving S p W e o F w j y - moving S p W e o F w j x| ≤ 4^reserve o) ∧
    (∀ j, |fixed S e o F w j y - fixed S e o F w j x| ≤ 4^reserve o) := by
  constructor
  · exact fun j => (active_distance F _ _ j.1).trans (column_distance p e o h j.2)
  intro j
  rw [fixed_diff sub (natural_iff.mp h).1]
  refine (Record.bounded F _ _ _).trans ?_
  rw [e.isometry.dist_eq]
  linarith only [origin_distance h o,enough_room o,norm_nonneg o,Junction.Mesh.width_pos E]

end CutOverlaps.History.Junction.Ledger
end

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]
variable {w : Ω → Word A n}

omit [Countable A] [MeasurableSingletonClass A] in
/-- With no moving subspace there are no visible moving coordinates.
The exponent of the level-counting bound can be zero. -/
theorem immobile (noMotion : F = ⊥) :
    sparse (moving S p W e o F w) n C 0 := by
  intro X hx
  have null : X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨x,y,i,v⟩ := hx j hj
    have hn := v.pos
    have triv (z : Space K) : Orbit.active F z = 0 := by
      have h := split_plane F z
      rw [noMotion, Submodule.starProjection_bot, ContinuousLinearMap.zero_apply, add_zero] at h
      exact sub_eq_zero.mpr (by rw [noMotion,h])
    simp only [moving, triv, sub_self, abs_zero, lt_self_iff_false] at hn
  simp [null]

end CutOverlaps.History.Junction.Ledger
end

/-! A uniform comparison between coordinate bounds and
the operator norm, with no nonzero dimension assumption. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable {j : ℕ} {q r : ℝ}

theorem basis_sum (x : Space K) :
    x = ∑ i, x i • EuclideanSpace.single i (1:ℝ) := by
  apply PiLp.ext
  intro j
  change x j = Record.coords (∑ i, x i • EuclideanSpace.single i (1:ℝ)) j
  rw [map_sum,Finset.sum_apply]
  have eq (i : K) : Record.coords (x i • EuclideanSpace.single i (1:ℝ)) j =
      if j = i then x i else 0 := by
    change x i * EuclideanSpace.single i (1:ℝ) j = _
    simp
  simp_rw [eq]
  simp

theorem basis_size (i : K) : ‖EuclideanSpace.single i (1:ℝ)‖ = 1 :=
  (PiLp.norm_single 2 (fun _ : K => ℝ) i (1:ℝ)).trans norm_one

theorem norm_of_coefficients (x : Space K) (pq : 0 ≤ q) (h : ∀ i, q * |x i| ≤ r) :
    q * ‖x‖ ≤ Fintype.card K * r := by
  calc
    _ = q * ‖∑ i, x i • EuclideanSpace.single i (1:ℝ)‖ :=
      congrArg (fun y => q * ‖y‖) (basis_sum x)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pq).trans (by
      rw [Finset.mul_sum]
      simpa only [norm_smul,basis_size,Real.norm_eq_abs,mul_one,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)))

omit [MeasurableSpace E] in
theorem basis_control (e : E ≃ₗᵢ[ℝ] Space K) (f : E →L[ℝ] E)
    (pr : 0 ≤ r) (h : ∀ i, ‖f (e.symm (EuclideanSpace.single i 1))‖ ≤ r) :
    ‖f‖ ≤ Fintype.card K * r := by
  apply f.opNorm_le_bound (by positivity)
  intro x
  have a : x = ∑ i, e x i • e.symm (EuclideanSpace.single i 1) := by
    have z := congrArg e.symm (basis_sum (e x))
    simpa only [e.symm_apply_apply,map_sum,map_smul] using z
  calc
    _ = ‖f (∑ i, e x i • e.symm (EuclideanSpace.single i 1))‖ := congrArg (fun y => ‖f y‖) a
    _ ≤ ∑ _i : K, r * ‖x‖ := by
      rw [map_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,mul_comm]
      exact mul_le_mul (h i) ((PiLp.norm_apply_le (e x) i).trans_eq (e.norm_map x))
        (norm_nonneg _) pr
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end CutOverlaps.History.Junction.Ledger
end
