module
public import TriplePrice.Pivots
public import TriplePrice.Window

/-!
# Counting pivots on prefixes

Projection onto a final segment counts pivots in that segment.
Intersection with an initial segment does the same for initial segments.
This connects the residue comparison to the pivot weights in Tensor.lean.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module Finset
open scoped Classical
variable {k I A V X : Type*} [Field k] [LinearOrder A]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup X] [Module k X]

theorem rank_split (U : Submodule k V) (f : V →ₗ[k] X) :
    finrank k (U.map f) + finrank k ↥(U ⊓ LinearMap.ker f) = finrank k U := by
  have eq : ((f.domRestrict U).ker.map U.subtype) = U ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩, hx.2, rfl⟩
  rw [← eq, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact (f.domRestrict U).finrank_range_add_finrank_ker

theorem rank_loss_map (U W : Submodule k V) (f : V →ₗ[k] X) (b : ℕ)
    (h : finrank k U ≤ finrank k ↥(U ⊓ W) + b) :
    finrank k (U.map f) ≤ finrank k (W.map f) + b := by
  have h₁ := rank_split U f
  have h₂ := rank_split (U ⊓ W) f
  have hi : (U ⊓ W) ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker f :=
    inf_le_inf_right _ inf_le_left
  have hm : (U ⊓ W).map f ≤ W.map f := Submodule.map_mono inf_le_right
  have h₃ := Submodule.finrank_mono hi
  have h₄ := Submodule.finrank_mono hm
  omega

variable [Fintype I]

/-- Distinct last positions count the dimension of the subspace. -/
theorem card_pivots {a : I → A} (ha : Function.Injective a) (U : Submodule k (I → k)) :
    (pivots a U).card = finrank k U := by
  generalize he : pivots a U = S
  induction S using Finset.strongInductionOn generalizing U
  · rename_i S ih
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image S a hS
      let f : (I → k) →ₗ[k] k := LinearMap.proj i
      let W := U ⊓ LinearMap.ker f
      have hw : pivots a W = S.erase i := by
        ext j
        rw [mem_erase, ← he, mem_pivots, mem_pivots]
        constructor
        · rintro ⟨x, hx, hend⟩
          refine ⟨?_, x, hx.1, hend⟩
          intro hji
          subst j
          exact hend.1 hx.2
        · rintro ⟨hne, x, hx, hend⟩
          have hj : j ∈ S := he ▸ mem_pivots.mpr ⟨x,hx,hend⟩
          have hlt := lt_of_le_of_ne (hmax j hj) (fun h => hne (ha h))
          exact ⟨x, ⟨hx, hend.2 i hlt⟩, hend⟩
      have hr := ih (S.erase i) (erase_ssubset hi) W hw
      have hdim := rank_split U f
      have hone : finrank k (U.map f) = 1 := by
        have hpi : Pivot a U i := mem_pivots.mp (he.symm ▸ hi)
        obtain ⟨x,hx,hx'⟩ := hpi
        apply le_antisymm
        · simpa using (U.map f).finrank_le
        · apply Submodule.one_le_finrank_iff.mpr
          intro hu
          have hx'1 : f x ∈ U.map f := ⟨x,hx,rfl⟩
          rw [hu] at hx'1
          exact hx'.1 hx'1
      change finrank k (U.map f) + finrank k W = _ at hdim
      rw [card_erase_of_mem hi] at hr
      have := Finset.card_pos.mpr hS
      omega
    · have hem := Finset.not_nonempty_iff_eq_empty.mp hS
      have hu : U = ⊥ := by
        apply bot_unique
        intro x hx
        change x = 0
        funext i
        by_contra hn
        let T := univ.filter fun j => x j ≠ 0
        have hT : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hn⟩⟩
        obtain ⟨j,hj,hmax⟩ := exists_max_image T a hT
        apply hS
        refine ⟨j, ?_⟩
        rw [← he, mem_pivots]
        refine ⟨x,hx,(mem_filter.mp hj).2,?_⟩
        intro l hl
        by_contra hne
        exact hl.not_ge (hmax l (mem_filter.mpr ⟨mem_univ _, hne⟩))
      rw [hem, hu, finrank_bot, card_empty]

/-- Intersections with initial segments count the retained last pivots. -/
theorem rank_supported {a : I → A} (ha : Function.Injective a)
    (U : Submodule k (I → k)) (J : Finset I)
    (hj : ∀ i ∈ J, ∀ l, a l ≤ a i → l ∈ J) :
    finrank k (supported U J) = ((pivots a U).filter (· ∈ J)).card := by
  rw [← card_pivots ha]
  congr 1
  ext i
  rw [mem_filter, mem_pivots, mem_pivots]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨x,hx.1,he⟩, Classical.byContradiction fun h => he.1 (hx.2 i h)⟩
  · rintro ⟨⟨x,hx,he⟩,hi⟩
    exact ⟨x, ⟨hx, fun l hl => he.2 l (lt_of_not_ge fun hle => hl (hj i hi l hle))⟩,he⟩

/-- A projection onto a final segment counts the other pivot set. -/
theorem rank_prefix {a : I → A} (ha : Function.Injective a)
    (U : Submodule k (I → k)) (J : Finset I)
    (hj : ∀ i ∈ J, ∀ l, a i ≤ a l → l ∈ J) :
    finrank k (U.map (prefixMap k J)) = ((pivots a U).filter (· ∈ J)).card := by
  have he : U ⊓ LinearMap.ker (prefixMap k J) = supported U Jᶜ := by
    ext x
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro i hi
      have heq : prefixMap k J x = 0 := h.2
      exact congrFun heq ⟨i, by simpa using hi⟩
    · intro h
      refine ⟨h.1, ?_⟩
      change prefixMap k J x = 0
      exact funext fun i => h.2 i.val (by simp [i.property])
  have hjc : ∀ i ∈ Jᶜ, ∀ l, a l ≤ a i → l ∈ Jᶜ := by
    intro i hi l hl
    exact mem_compl.mpr fun h => (mem_compl.mp hi) (hj l h i hl)
  have h := rank_split U (prefixMap k J)
  rw [he, rank_supported ha U _ hjc, ← card_pivots ha] at h
  have h' := card_filter_add_card_filter_not (s := pivots a U) (· ∈ J)
  simp only [mem_compl] at h
  omega

end TriplePrice
