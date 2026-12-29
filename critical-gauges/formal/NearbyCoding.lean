import NearbySlab

/-! Coding in the common invariant compact set, with no regularity
assumption on the attractor as the pair varies. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree FlagRecovery.Barrier.Address

theorem Small.nested (h : Small z) (x : Stream) :
    (⋂ n : ℕ, act z (part x n) '' slab).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_
    (slab_compact.image (act_continuous _ _))
    (fun _ => (slab_compact.image (act_continuous _ _)).isClosed)
  · intro n
    rw [part_succ]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,h.in_slab [x n] hu,(act_app _ _ _ _).symm⟩
  exact fun _ => ⟨_,0,slab_zero,rfl⟩

def Small.read (h : Small z) (x : Stream) := (h.nested x).choose
def Small.limitSet (h : Small z) := Set.range h.read

theorem Small.part_mem (h : Small z) (x : Stream) (n : ℕ) :
    h.read x ∈ act z (part x n) '' slab := mem_iInter.mp (h.nested x).choose_spec n

theorem Small.sub (h : Small z) : h.limitSet ⊆ slab := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,hv,e⟩ := h.part_mem x 0
  exact e ▸ h.in_slab _ hv

theorem Small.read_cont (h : Small z) : Continuous h.read := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε he
  obtain ⟨n,sz⟩ := exists_pow_lt_of_lt_one (show 0 < ε/6 by positivity)
    (show (61:ℝ)/100 < 1 by norm_num)
  let w := part x n
  have open_box : IsOpen (box w) :=
    isOpen_set_pi (Finset.finite_toSet _) (fun _ _ => isOpen_discrete _)
  have at_x : x ∈ box w := by rw [in_box]; simp [w]
  filter_upwards [open_box.mem_nhds at_x] with y hy
  have eq := (in_box y w).mp hy
  rw [show w.length = n from part_length x n] at eq
  obtain ⟨a,ha,ea⟩ := h.part_mem y n
  obtain ⟨b,hb,eb⟩ := h.part_mem x n
  have d : dist a b ≤ 6 := by
    linarith only [mem_closedBall.mp ha.1.1,mem_closedBall.mp hb.1.1,
      dist_triangle a 0 b,dist_comm (0:Point) b]
  rw [← ea,← eb,eq]
  refine (h.dist_word w a b).trans_lt ?_
  rw [show w.length=n from part_length x n]
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((61:ℝ)/100)^n)).trans_lt
    (by linarith only [sz])

theorem Small.limit_word (h : Small z) (x : Stream) :
    Tendsto (fun n : ℕ => act z (part x n) 0) atTop (𝓝 (h.read x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have d := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (61:ℝ)/100)
    (by norm_num)
  filter_upwards [d.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  obtain ⟨y,hy,e⟩ := h.part_mem x n
  rw [← e]
  have c := (h.dist_word (part x n) 0 y).trans (mul_le_mul_of_nonneg_left
    ((dist_comm _ _).le.trans (mem_closedBall.mp hy.1.1)) (by positivity))
  rw [part_length] at c
  exact c.trans_lt ((lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp hn)

theorem Small.addresses (h : Small z) : Addresses (system z) (shift z) h.read :=
  ⟨h.read_cont,h.limit_word⟩

theorem Small.prepend (h : Small z) (i : Bool) (x : Stream) :
    h.read (FlagRecovery.Barrier.Address.prepend i x) = act z [i] (h.read x) := by
  have a := (h.limit_word (FlagRecovery.Barrier.Address.prepend i x)).comp (tendsto_add_atTop_nat 1)
  have b := ((act_continuous z [i]).continuousAt.tendsto.comp (h.limit_word x))
  apply tendsto_nhds_unique a
  exact b.congr fun n => by simp only [Function.comp_apply,part_prepend]; rfl

theorem Small.compact (h : Small z) : IsCompact h.limitSet :=
  isCompact_range h.read_cont

theorem Small.step (h : Small z) (i : Bool) : MapsTo (act z [i]) h.limitSet h.limitSet := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,h.prepend i x⟩

theorem Small.maps (h : Small z) (w : Path) : MapsTo (act z w) h.limitSet h.limitSet := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (h.step i).comp ih

theorem Small.equation (h : Small z) :
    h.limitSet = act z [false] '' h.limitSet ∪ act z [true] '' h.limitSet := by
  apply Subset.antisymm _ (union_subset (h.step false).image_subset (h.step true).image_subset)
  rintro _ ⟨x,rfl⟩
  let y (n : ℕ) := x (n+1)
  have e : FlagRecovery.Barrier.Address.prepend (x 0) y = x := by
    funext n
    cases n <;> rfl
  have eq := h.prepend (x 0) y
  rw [e] at eq
  cases d : x 0
  · exact Or.inl ⟨_,⟨y,rfl⟩,by rw [← d,eq]⟩
  exact Or.inr ⟨_,⟨y,rfl⟩,by rw [← d,eq]⟩

theorem Small.start (h : Small z) : (0:Point) ∈ h.limitSet := by
  let x : Stream := fun _ => false
  have b : FlagRecovery.Barrier.Address.prepend false x = x := by
    funext n
    cases n <;> rfl
  have e := h.prepend false x
  rw [b] at e
  have d := h.dist_word [false] (h.read x) 0
  rw [← e,show act z [false] 0 = 0 from by simp [act_cons,shift],
    List.length_singleton,pow_one] at d
  exact ⟨x,dist_le_zero.mp (by linarith only [d])⟩

theorem Small.disjoint (h : Small z) :
    Disjoint (act z [false] '' h.limitSet) (act z [true] '' h.limitSet) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have b := h.letter_gap (h.sub hx) (h.sub hy)
  rw [e,dist_self] at b
  norm_num at b

end Critical.Cantor.Near
end
