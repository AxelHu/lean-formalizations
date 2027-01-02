import FWScore

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {X ι : Type*} [MetricSpace X] [DecidableEq ι]
  {u d : ℝ} {s : Finset ι} {i : ι} {v : ι → X} {A : Set X}

theorem Maximizes.insertion (h : Maximizes A u s v) (hi : i ∉ s)
    {x : X} (hx : x ∈ A) : ∏ j ∈ s, dist x (v j) ≤ u := by
  let w := Function.update v i x
  have he (j) (hj : j ∈ s) : w j = v j :=
    Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
  have hw (j) : w j ∈ A := by
    by_cases hj : j = i
    · simpa [hj,w]
    · simpa [w,hj] using h.nodes j
  have hs : score u s w = score u s v := by unfold score; rw [volumeSq_congr he]
  have hp : ∏ j ∈ s, dist (w i) (w j) = ∏ j ∈ s, dist x (v j) :=
    prod_congr rfl fun j hj => by rw [he j hj,show w i = x by simp [w]]
  have hm := h.best (insert i s) w hw
  rw [score_split u w (mem_insert_self i s),erase_insert hi,hs,hp] at hm
  have hz := le_of_mul_le_mul_left (hm.trans (mul_one _).ge) h.positive
  apply le_of_sq_le_sq _ h.scale.le
  simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos h.scale)).mp hz

omit [MetricSpace X] in
theorem erase_nodes [DecidableEq X] (hv : Set.InjOn v s) (hi : i ∈ s) :
    (s.image v).erase (v i) = (s.erase i).image v := by
  ext x
  simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hne,j,hj,rfl⟩
    exact ⟨j,⟨fun e => hne (congrArg v e),hj⟩,rfl⟩
  · rintro ⟨j,⟨hne,hj⟩,rfl⟩
    exact ⟨hv.ne hj hi hne,j,hj,rfl⟩

/-- Finite sharp add, delete and exchange inequalities. The parameter q is
a uniform cardinality bound deduced from the diameter and penalty. -/
theorem extremal_set [DecidableEq X] (hc : IsCompact A) (hne : A.Nonempty)
    (hu : 0 < u) (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d)
    {q : ℕ} (hq : d^q < u) :
    ∃ S : Finset X, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ q ∧
      (∀ z ∈ A, ∏ x ∈ S, dist z x ≤ u) ∧
      ∀ b ∈ S, u ≤ ∏ x ∈ S.erase b, dist b x ∧
        ∀ z ∈ A, ∏ x ∈ S.erase b, dist z x ≤ ∏ x ∈ S.erase b, dist b x := by
  obtain ⟨s,v,h⟩ := maximize (ι := Fin (q+1)) hc hne hu
  have hlt : s.card < Fintype.card (Fin (q+1)) := by
    rw [card_lt_iff_ne_univ]
    intro hs
    let i : Fin (q+1) := 0
    have hi : i ∈ s := hs.symm ▸ mem_univ i
    have hbd : ∏ j ∈ s.erase i, dist (v i) (v j) ≤ d^q := by
      calc
        _ ≤ ∏ _j ∈ s.erase i, d := prod_le_prod (fun _ _ => dist_nonneg) fun j _ =>
          hd _ (h.nodes i) _ (h.nodes j)
        _ = _ := by rw [prod_const,card_erase_of_mem hi,hs]; simp
    exact (hq.not_ge ((h.deletion hi).trans hbd))
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin (q+1))).card by simpa only [card_univ] using hlt)
  refine ⟨s.image v,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact h.nodes j
  · rw [card_image_of_injOn h.injective]
    rw [Fintype.card_fin] at hlt
    omega
  · intro z hz
    rw [prod_image h.injective]
    exact h.insertion hi hz
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hv := h.injective.mono (show ↑(s.erase j) ⊆ (s:Set (Fin (q+1)))
      by exact_mod_cast erase_subset j s)
    rw [erase_nodes h.injective hj,prod_image hv]
    refine ⟨h.deletion hj,?_⟩
    intro z hz
    rw [prod_image hv]
    exact h.replacement hj hz

end FiniteWhitney
