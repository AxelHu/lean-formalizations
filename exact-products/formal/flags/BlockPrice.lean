import BlockThreshold

/-! Rigid filling of an entire rectangle and the change of resolution. -/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {P R : Finset ι} {w : ι → ℝ} {s x t : ℝ} {g : ι → κ} {b : κ}

theorem rigid_block (inc : R ⊆ P)
    (cls : ∀ i ∈ P, i ∈ R ↔ g i = b)
    {a z : ι} (ha : a ∈ R) (hz : z ∈ R) (order : w a < w z)
    (pos : ∀ i ∈ P, 0 < w i) (xp : 0 < x) (tp : 0 < t)
    (generic : ∀ i ∈ R, ∀ j ∈ P \ R, x ≠ w i / w j)
    (lo : cost w (slow P w (rate R x t)) ≤ s)
    (hi : s ≤ cost w (reached P w (rate R x t)))
    (dirs : Bounds P g w (rate R x t) s) :
    let L := slow P w (rate R x t)
    let E := reached P w (rate R x t)
    (R ⊆ E ∧ cost w (R ∪ L) ≤ s) ∨ (Disjoint R L ∧ s ≤ cost w (E \ R)) := by
  let θ := rate R x t
  let L := slow P w θ
  let E := reached P w θ
  have th (i : ι) : 0 ≤ θ i := by unfold θ rate; split <;> positivity
  have ep : E ⊆ P := filter_subset _ _
  have lp : L ⊆ P := filter_subset _ _
  have tie {i : ι} (hi : i ∈ R) (ie : i ∈ E) (il : i ∉ L) : E ⊆ R ∪ L :=
    only_inside_ties pos generic hi ie il
  by_cases meets : ∃ j ∈ R, j ∈ L
  · left
    obtain ⟨j, jr, jl⟩ := meets
    have rh : R ⊆ hull P g L := by
      intro i ir
      have eq := ((cls j (inc jr)).mp jr).trans ((cls i (inc ir)).mp ir).symm
      exact mem_filter.mpr ⟨inc ir, j, jl, eq⟩
    have re : R ⊆ E := rh.trans dirs.project
    refine ⟨re, ?_⟩
    by_cases rl : R ⊆ L
    · rw [union_eq_right.mpr rl]
      exact lo
    obtain ⟨i, ir, il⟩ := not_subset.mp rl
    have eh : E ⊆ hull P g L := by
      intro k ke
      rcases mem_union.mp (tie ir (re ir) il ke) with kr | kl
      · exact rh kr
      exact mem_filter.mpr ⟨ep ke, k, kl, rfl⟩
    have low := (cost_mono eh (w := θ) (fun i _ => th i)).trans dirs.span
    have eq := add_critical (P := P) (θ := θ) (w := w)
    have ws : cost w E ≤ s := by
      change cost θ E ≤ cost θ L + s - cost w L at low
      change cost θ E = cost θ L + cost w E - cost w L at eq
      linarith
    have le : L ⊆ E := by
      intro k kl
      exact mem_filter.mpr ⟨lp kl, (mem_filter.mp kl).2.le⟩
    exact (cost_mono (union_subset re le) (fun i hi => (pos i (ep hi)).le)).trans ws
  · right
    have sep : Disjoint R L := disjoint_left.mpr fun i ir il => meets ⟨i,ir,il⟩
    refine ⟨sep, ?_⟩
    by_cases empty : ∃ j ∈ R, j ∈ E
    · obtain ⟨j, jr, je⟩ := empty
      have sub := tie jr je (disjoint_left.mp sep jr)
      have out : z ∉ E := by
        intro ze
        have wt : w z ≤ θ z := (mem_filter.mp ze).2
        have same : θ z = θ a := by simp [θ, rate, ha, hz]
        exact meets ⟨a,ha,mem_filter.mpr ⟨inc ha, order.trans_le (wt.trans_eq same)⟩⟩
      have cl : core P g E ⊆ L := by
        intro i hi
        obtain ⟨ip, all⟩ := mem_filter.mp hi
        rcases mem_union.mp (sub (all i ip rfl)) with ir | il
        · have eq := ((cls z (inc hz)).mp hz).trans ((cls i ip).mp ir).symm
          exact (out (all z (inc hz) eq)).elim
        exact il
      have upper := dirs.inter.trans (cost_mono cl (w := θ) (fun i _ => th i))
      have ls : s ≤ cost w L := by
        change cost θ L + s - cost w L ≤ cost θ L at upper
        linarith only [upper]
      have le : L ⊆ E \ R := by
        intro i il
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨lp il, (mem_filter.mp il).2.le⟩,
          disjoint_left.mp sep.symm il⟩
      exact ls.trans (cost_mono le (fun i ii => (pos i (ep (mem_sdiff.mp ii).1)).le))
    · have eq : E \ R = E := by
        ext j
        exact mem_sdiff.trans ⟨And.left, fun je => ⟨je, fun jr => empty ⟨j,jr,je⟩⟩⟩
      rwa [eq]

/-- It suffices to have the geometric estimates when a single block is
reweighted. No assumption on the multiplicity of other weights is used. -/
theorem vary (inc : R ⊆ P) (cls : ∀ i ∈ P, i ∈ R ↔ g i = b)
    {a z : ι} (ha : a ∈ R) (hz : z ∈ R) (order : w a < w z)
    (pos : ∀ i ∈ P, 0 < w i) (sp : 0 < s)
    (direction : ∀ x : ℝ, 0 < x → ∀ t : ℝ, 0 < t →
      cost w (slow P w (rate R x t)) ≤ s →
      s ≤ cost w (reached P w (rate R x t)) →
      Bounds P g w (rate R x t) s) :
    cost w P ≤ s := by
  by_contra! loss
  obtain ⟨x, u, xp, _, low, high, small, large, generic⟩ :=
    choose_price ha order inc pos sp loss
  obtain ⟨t, tp, lo, hi⟩ := normalize R ⟨a,inc ha⟩ pos sp loss xp
  have dirs := direction x xp t tp lo hi
  rcases rigid_block inc cls ha hz order pos xp tp generic lo hi dirs with
    ⟨re, filled⟩ | ⟨disj, empty⟩
  · have wz : w z ≤ t*x := by
      simpa [rate, hz] using (mem_filter.mp (re hz)).2
    have ut : u < t := lt_of_mul_lt_mul_right (high.trans_le wz) xp.le
    have sub : R ∪ P.filter (fun i => w i ≤ u) ⊆ R ∪ slow P w (rate R x t) := by
      intro i h
      by_cases ir : i ∈ R
      · exact mem_union_left _ ir
      obtain ⟨ip, iu⟩ := mem_filter.mp ((mem_union.mp h).resolve_left ir)
      exact mem_union_right _ (mem_filter.mpr ⟨ip, by simpa [rate,ir] using iu.trans_lt ut⟩)
    have pp : R ∪ slow P w (rate R x t) ⊆ P := union_subset inc (filter_subset _ _)
    exact (not_le.mpr large)
      ((cost_mono sub (fun i hi => (pos i (pp hi)).le)).trans filled)
  · have wa : t*x ≤ w a := by
      by_contra! lt
      apply disjoint_left.mp disj ha
      exact mem_filter.mpr ⟨inc ha, by simpa [rate,ha] using lt⟩
    have tu : t < u := lt_of_mul_lt_mul_right (wa.trans_lt low) xp.le
    have sub : reached P w (rate R x t) \ R ⊆ (P.filter (fun i => w i < u)) \ R := by
      intro i h
      obtain ⟨ie, ir⟩ := mem_sdiff.mp h
      obtain ⟨ip, iw⟩ := mem_filter.mp ie
      have it : w i ≤ t := by simpa [rate, ir] using iw
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ip, it.trans_lt tu⟩, ir⟩
    exact (not_le.mpr small) (empty.trans
      (cost_mono sub (fun i hi => (pos i (mem_filter.mp (mem_sdiff.mp hi).1).1).le)))

end FlagRecovery.Price
