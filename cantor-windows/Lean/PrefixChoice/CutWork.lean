module
public import PrefixChoice.CutHeights

/-!
# An exact formula for the work remaining below an r-way cut
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {U : Type} [DecidableEq U]

noncomputable def branchAt (T : Finset (ℕ → α)) (h : (ℕ → α) → U) (b : U) :=
  T.filter fun x => h x = b

/-- Total branching height for r=1. For general r, remove the first r−1
splits, with multiplicity, from the decreasing list of split heights. -/
noncomputable def work (T : Finset (ℕ → α)) (n r : ℕ) :=
  ∑ i ∈ range n, (#(nodes T (i+1)) - r)

theorem branch_positive {h : (ℕ → α) → U} {b : U} (hb : b ∈ T.image h) :
    1 ≤ #(nodes (branchAt T h b) n) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩

theorem branch_below {h : (ℕ → α) → U}
    (hf : ∀ x y, x ∈ T → y ∈ T → h x = h y → seg n x = seg n y) (b : U) :
    #(nodes (branchAt T h b) n) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hxb⟩ := mem_filter.mp hx'
  obtain ⟨hy,hyb⟩ := mem_filter.mp hy'
  exact hf _ _ hx hy (hxb.trans hyb.symm)

theorem branch_above {h : (ℕ → α) → U}
    (hg : ∀ x y, seg n x = seg n y → h x = h y) :
    ∑ b ∈ T.image h, #(nodes (branchAt T h b) n) = #(nodes T n) := by
  let t (b) := nodes (branchAt T h b) n
  have he : (T.image h).biUnion t = nodes T n := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      exact mem_image_of_mem _ (mem_filter.mp hw).1
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hw,mem_image_of_mem _
        (mem_filter.mpr ⟨hw,rfl⟩)⟩
  have hd : (↑(T.image h) : Set U).PairwiseDisjoint t := by
    intro b _ c _ hne
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,hvw⟩ := mem_image.mp hy
    exact hne ((mem_filter.mp hw).2.symm.trans
      ((hg w v hvw.symm).trans (mem_filter.mp hv).2))
  rw [← he,card_biUnion hd]

theorem branch_total {h : (ℕ → α) → U} (hr : #(T.image h) = r)
    (hg : ∀ x y, seg n x = seg n y → h x = h y) :
    ∑ b ∈ T.image h, (#(nodes (branchAt T h b) n) - 1) = #(nodes T n) - r := by
  have he : ∑ b ∈ T.image h, #(nodes (branchAt T h b) n) =
      (∑ b ∈ T.image h, (#(nodes (branchAt T h b) n) - 1)) + r := by
    rw [← hr]
    calc
      _ = ∑ b ∈ T.image h, ((#(nodes (branchAt T h b) n) - 1) + 1) := by
        refine sum_congr rfl fun b hb => (Nat.sub_add_cancel (branch_positive hb)).symm
      _ = _ := by rw [sum_add_distrib]; simp
  rw [← branch_above hg,he,Nat.add_sub_cancel]

/-- Cutting through a simultaneous split does not require any extra level.
The labels h split its children into just enough classes. -/
theorem partition_work (hr : 2 ≤ r) (ht : r ≤ #(nodes T n)) :
    ∃ (j : ℕ) (h : (ℕ → α) → (Fin (j+1) → α)), #(T.image h) = r ∧
      (∑ b ∈ T.image h, #(nodes (branchAt T h b) n)) = #(nodes T n) ∧
      (∑ b ∈ T.image h, work (branchAt T h b) n 1) = work T n r := by
  obtain ⟨j,hj,hf,hg⟩ := first_crossing hr ht
  have hn : T.Nonempty := by
    by_contra hu
    rw [not_nonempty_iff_eq_empty.mp hu] at ht
    simp [nodes] at ht
    omega
  obtain ⟨h,hs,hu,hv⟩ := intermediate hn (seg j) (seg (j+1))
    (fun _ _ he => seg_shorten (Nat.le_succ j) he) hf.le hg
  refine ⟨j,h,hs,branch_above (h := h) (T := T) (n := n) (fun _ _ he => hu _ _ (seg_shorten hj he)),?_⟩
  unfold work
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i+1 ≤ j
  · have hm := (nodes_mono T hi).trans hf.le
    rw [Nat.sub_eq_zero_of_le hm]
    refine sum_eq_zero fun b _ => Nat.sub_eq_zero_of_le ?_
    exact branch_below (T := T) (n := i+1) (h := h) (fun x y hx hy hxy => seg_shorten hi (hv x y hx hy hxy)) b
  · exact branch_total (T := T) (n := i+1) (h := h) hs (fun x y he => hu x y (seg_shorten (by omega) he))

end PrefixChoice.Window
