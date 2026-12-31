import MahlerCurves.Columns

/-! Echelon step for a lattice of integer polynomials. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

def entry (i : Fin n) : Column n →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap

theorem entry_apply (i : Fin n) (x : Column n) : entry i x = x i := rfl

variable {L : Submodule ℤ (Column n)}

def TopIndex (L : Submodule ℤ (Column n)) (i : Fin n) :=
  (∃ x ∈ L, x i ≠ 0) ∧ ∀ x ∈ L, ∀ j : Fin n, i < j → x j = 0

theorem top_index (h : L ≠ ⊥) : ∃ i, TopIndex L i := by
  classical
  obtain ⟨x,hx,hn⟩ := L.ne_bot_iff.mp h
  let s := Finset.univ.filter fun i => ∃ y ∈ L, y i ≠ 0
  have hs : s.Nonempty := by
    have ht : ∃ i, x i ≠ 0 := by
      by_contra! he
      exact hn (by ext i; exact he i)
    obtain ⟨i,hi⟩ := ht
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,hx,hi⟩⟩
  refine ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,?_⟩
  intro y hy j hj
  by_contra hn'
  exact (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hn'⟩)).not_gt hj

theorem TopIndex.lower {i : Fin n} (h : TopIndex L i) :
    ∀ z ∈ hull (low (entry i) L), (col n z).degree < (i.val : WithBot ℕ) := by
  intro z hz
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy',he⟩ := (low_mem _ _ _).mp hy
    by_cases hkn : k < n
    · let j : Fin n := ⟨k,hkn⟩
      rw [show k = j.val from rfl,col_coeff]
      rcases (show i ≤ j from hk).eq_or_lt with hij | hij
      · rw [← hij]; exact he
      · exact h.2 y hy' j hij
    · exact col_high y (le_of_not_gt hkn)
  | zero => rw [map_zero,coeff_zero]
  | add _ _ _ _ hx hy => rw [map_add,coeff_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [map_smul,coeff_smul,hx,smul_zero]

theorem entry_discrete (i : Fin n) (hL : L ≤ integral _) :
    DiscreteTopology (high (entry i) L) := by
  apply discrete_of_norm (d := 1) one_pos
  intro x hx hn
  obtain ⟨y,hy,rfl⟩ := (high_mem _ _ _).mp hx
  obtain ⟨u,hu⟩ := hL hy i
  apply one_le_pow₀
  rw [entry_apply,hu,Real.norm_eq_abs,← Int.cast_abs]
  rw [entry_apply,hu] at hn
  exact_mod_cast Int.one_le_abs (show u ≠ 0 from fun he => hn (by rw [he,Int.cast_zero]))

theorem TopIndex.rank {i : Fin n} (h : TopIndex L i) (hL : L ≤ integral _) :
    rk (high (entry i) L) = 1 := by
  letI := entry_discrete i hL
  have hu := rank_le (high (entry i) L)
  rw [Module.finrank_self] at hu
  have hn : rk (high (entry i) L) ≠ 0 := by
    intro he
    obtain ⟨x,hx,he'⟩ := h.1
    have hh : hull (high (entry i) L) = ⊥ :=
      Submodule.finrank_eq_zero.mp ((hull_rank _).trans he)
    have hm : entry i x ∈ hull (high (entry i) L) :=
      subset_span ((high_mem _ _ _).mpr ⟨x,hx,rfl⟩)
    rw [hh,Submodule.mem_bot] at hm
    exact he' hm
  omega

theorem TopIndex.step {i : Fin n} (h : TopIndex L i) (hL : L ≤ integral _) :
    ∃ x ∈ L, x i ≠ 0 ∧
      disc L = disc (low (entry i) L) * ‖out (low (entry i) L) x‖^2 ∧
      rk L = rk (low (entry i) L) + 1 := by
  letI := ((integral_form _).down hL).discrete
  letI := entry_discrete i hL
  let b := Module.finBasis ℤ (low (entry i) L)
  let d := high (entry i) L
  let c : Basis Unit ℤ d := (Module.finBasis ℤ d).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_unit]; exact h.rank hL))
  obtain ⟨y,hy,he,hv,hr⟩ := basis_split (entry i) L b c
  refine ⟨y (),hy (),?_,?_,by simpa using hr⟩
  · change (entry i ∘ y) () ≠ 0
    rw [he]
    exact (rows_independent c).ne_zero ()
  · rw [hv]
    congr 1
    exact sqVol_one _

end MahlerCurves
