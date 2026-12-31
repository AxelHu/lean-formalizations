import CommutingLifts.LieVerticesColumnLabel
import CommutingLifts.LieVerticesLabelsAll

/-!
# The actual labelled Dynkin rank reads the integral matrix.

These identities apply the integral rank theorem for standard polytabloids.
-/
namespace DotLie39

open CommutingLifts LieVertices Labels Packed
open Module
open scoped Classical Matrix

noncomputable section

variable {n p : ℕ} (K : Type) [Field K]

theorem gram_eq_dimension (u : Shapes n p) :
    (gram (K := K) p n u).rank = finrank K (irreducible K u) := by
  unfold gram
  rw [(shape u).reduce_gram]
  exact (shape u).standard_dimension K (rows_sorted u).antitone_get

theorem paired_eq_count (u : Shapes n p) :
    (paired (K := K) p n u).rank = count K u := by
  unfold paired count
  rw [(shape u).reduce_paired]
  exact (shape u).standard_dynkin_rank K (rows_sorted u).antitone_get

theorem known_integral_ranks {u : Entry} {μ : Shapes n p} (h : Known K u μ) :
    (gram (K := K) p n μ).rank = u.size ∧
    (paired (K := K) p n μ).rank = u.copies :=
  ⟨(gram_eq_dimension K μ).trans h.dim, (paired_eq_count K μ).trans h.mult⟩

open Flags.Partition
open Actual Dynkin

variable [Fact p.Prime] [CharP K p]
variable {ι : Type} [Fintype ι] {N : ℕ} {P : Subgroup (Sn N)}
    {d : Parts K (Sn N) (lie K N) ι}

theorem fibres_eq_count (a : Catalogue.ListAt n P d) (u : Shapes n p) :
    Fintype.card {i : d.Occurs P // name p a i = u} = count K u :=
  (name_rank p a u).2.trans (paired_eq_count K u)

theorem support_eq_positive_count (a : Catalogue.ListAt n P d) (u : Shapes n p) :
    u ∈ Set.range (name p a) ↔ 0 < count K u := by
  rw [appears p a u, paired_eq_count K u]

theorem occurrence_total_by_table {m : ℕ} (a : Catalogue.ListAt n P d)
    (entry : Fin m → Entry) (label : Fin m ≃ Shapes n p)
    (h : ∀ i, Known K (entry i) (label i)) :
    Fintype.card (d.Occurs P) = ∑ i : Fin m, (entry i).copies := by
  rw [sum_ranks p a, ← Equiv.sum_comp label]
  exact Finset.sum_congr rfl (fun i _ => (known_integral_ranks K (h i)).2)

theorem occurrence_each_by_table {m : ℕ} (a : Catalogue.ListAt n P d)
    (entry : Fin m → Entry) (label : Fin m ≃ Shapes n p)
    (h : ∀ i, Known K (entry i) (label i)) (i : Fin m) :
    Fintype.card {j : d.Occurs P // name p a j = label i} = (entry i).copies :=
  (fibres_eq_count K a (label i)).trans (h i).mult

end
end DotLie39
