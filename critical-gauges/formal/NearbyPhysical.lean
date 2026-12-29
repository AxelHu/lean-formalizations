import NearbyRaw

/-! The physical affine pair has an invariant attractor with
strong separation. The addresses use convergence from zero in
the original coordinates, with both generators unrestricted. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

open Tree

variable {P : Set Params} {r : Raw}

def steps (r : Raw) (i : Bool) (x : Point) := r.1 i x + r.2 i
def TightPair (r : Raw) := ∀ i, ‖r.1 i - matrices i‖ < 1/100

theorem tight_near : ∀ᶠ r in 𝓝 original, TightPair r := by
  unfold TightPair
  apply eventually_all.mpr
  intro i
  have t : Continuous (fun r : Raw => ‖r.1 i - matrices i‖) := by fun_prop
  exact t.continuousAt.eventually (gt_mem_nhds (by norm_num [original]))

theorem TightPair.bound (u : TightPair r) (i : Bool) : ‖r.1 i‖ ≤ 62/100 := by
  linarith only [u i,matrices_norm i,norm_sub_norm_le (r.1 i) (matrices i)]

theorem TightPair.euclidean (u : TightPair r) : EuclideanContractions r.1 := by
  refine ⟨19/20,by norm_num,by norm_num,?_⟩
  intro i x
  have b (j : Fin 3) : |r.1 i x j| ≤ |matrices i x j| + (1/100)*‖x‖ := by
    have v : |(r.1 i - matrices i) x j| ≤ (1/100)*‖x‖ :=
      (norm_le_pi_norm _ j).trans ((r.1 i-matrices i).le_of_opNorm_le (u i).le _)
    rw [ContinuousLinearMap.sub_apply,Pi.sub_apply] at v
    linarith only [v,abs_sub_abs_le_abs_sub (r.1 i x j) (matrices i x j)]
  obtain ⟨a,c,d⟩ := row_control i x
  have q {x z : ℝ} (h : |x| ≤ z) : x^2 ≤ z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have x₀ := q ((b 0).trans (add_le_add_left a _))
  have x₁ := q ((b 1).trans (add_le_add_left c _))
  have x₂ := q ((b 2).trans (add_le_add_left d _))
  have e := sup_le_euclid x
  simp only [square,Pi.zero_apply,sub_zero] at e ⊢
  linarith only [x₀,x₁,x₂,e,sq_nonneg ‖x‖]

theorem Admissible.restore_inj (a : Admissible P r) : Function.Injective (restore r) := by
  intro x y e
  exact a.regular.bijective.1 (add_right_cancel e)

theorem Admissible.step (a : Admissible P r) (i : Bool) (x : Point) :
    steps r i (restore r x) = restore r (act (normalized r) [i] x) := by
  rw [steps,restore,affineMap,map_add,add_assoc,a.linear,a.affine,act_cons,act_nil,
    affineMap,map_add,add_assoc]

theorem Admissible.action (a : Admissible P r) (w : Path) (x : Point) :
    affineWord r.1 r.2 w (restore r x) = restore r (act (normalized r) w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [affineWord,ih]
    exact a.step i _

def physicalSet {r : Raw} (k : Small (normalized r)) := restore r '' k.limitSet
def physicalRead {r : Raw} (k : Small (normalized r)) := restore r ∘ k.read

theorem restore_cont (r : Raw) : Continuous (restore r) := map_cont _ _

theorem physical_compact (k : Small (normalized r)) : IsCompact (physicalSet k) :=
  k.compact.image (restore_cont r)

theorem Admissible.physical_step (a : Admissible P r) (k : Small (normalized r)) (i : Bool) :
    steps r i '' physicalSet k = restore r '' (act (normalized r) [i] '' k.limitSet) := by
  rw [physicalSet,← image_comp,← image_comp]
  exact congrArg (fun f => f '' k.limitSet) (funext (a.step i))

theorem Admissible.physical_equation (a : Admissible P r) (k : Small (normalized r)) :
    physicalSet k = steps r false '' physicalSet k ∪ steps r true '' physicalSet k := by
  rw [a.physical_step,a.physical_step,← image_union,← k.equation]
  rfl

theorem Admissible.physical_disjoint (a : Admissible P r) (k : Small (normalized r)) :
    Disjoint (steps r false '' physicalSet k) (steps r true '' physicalSet k) := by
  rw [a.physical_step,a.physical_step,Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact Set.disjoint_left.mp k.disjoint hx ((a.restore_inj e) ▸ hy)

theorem Admissible.coding (a : Admissible P r) (k : Small (normalized r)) :
    Addresses r.1 r.2 (physicalRead k) := by
  refine ⟨(restore_cont r).comp k.read_cont,?_⟩
  intro x
  obtain ⟨u,e⟩ := map_onto (fixed r) a.regular.bijective.2 0
  change restore r u = 0 at e
  have v : Tendsto (fun n : ℕ => act (normalized r) (part x n) u) atTop (𝓝 (k.read x)) := by
    have d := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (61:ℝ)/100)
      (by norm_num)).mul_const (dist u 0)
    rw [zero_mul] at d
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [d.eventually (gt_mem_nhds (half_pos ep)),
      Metric.tendsto_nhds.mp (k.limit_word x) (ε/2) (half_pos ep)] with n b c
    have h := k.dist_word (part x n) u 0
    rw [part_length] at h
    exact (dist_triangle _ (act (normalized r) (part x n) 0) _).trans_lt
      ((add_lt_add (h.trans_lt b) c).trans_eq (add_halves _))
  apply ((restore_cont r).continuousAt.tendsto.comp v).congr
  intro n
  simp only [Function.comp_apply,← a.action,e]

end Critical.Cantor.Near
end
