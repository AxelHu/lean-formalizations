module
public import CommutingLifts.LieVerticesCountingAffine
public import CommutingLifts.LieVerticesCountingMarks

/-!
# Affine restriction on the copies indexed by actual subgroups
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual MulAction

variable {G X : Type} [Group G] [MulAction G X] {p : ℕ}

theorem supported_regular (h : Source.Elementary G p) :
    Supported (⊤ : Subgroup G) G p := by
  refine supported_iff.mpr ⟨fun x _ y _ => h.1 x y,fun x _ => h.2 x,?_⟩
  intro g _ a ha
  exact mul_right_cancel (show g * a = 1 * a by rwa [one_mul])

theorem conjugate_eq (ht : Supported (⊤ : Subgroup G) X p) {V U : Subgroup G} :
    Conjugate V U ↔ V = U := by
  constructor
  · rintro ⟨g,hg⟩
    ext x
    have he := (supported_iff.mp ht).abelian g⁻¹ (Subgroup.mem_top _) x (Subgroup.mem_top _)
    rw [hg x,he,mul_assoc,inv_mul_cancel,mul_one]
  · rintro rfl
    exact ⟨1,fun x => by simp⟩

variable [Fintype G]

theorem full_weyl (ht : Supported (⊤ : Subgroup G) X p) (V : Subgroup G) :
    Nat.card (Weyl V) = V.index := by
  have he (q : G ⧸ V) : stabilizer G q = V :=
    ((conjugate_eq ht).mp (coset_conjugate q)).symm
  have h := stabilizer_fibre V V
  rw [ite_eq_left ((conjugate_eq ht).mpr rfl), filter_true_of_mem (fun q _ => he q),
    card_univ, ← Nat.card_eq_fintype_card] at h
  exact h.symm

theorem top_level (p : ℕ) (G : Type) [Group G] :
    height p (⊤ : Subgroup G) = height p G :=
  congrArg (Nat.log p) Subgroup.card_top

variable [Fact p.Prime] {a : ℕ} {ι : Type} [Fintype ι] {Q : ι → Subgroup G}

theorem affine_top (ht : Supported (⊤ : Subgroup G) X p)
    (ha : height p G < a) {m : Subgroup G → ℕ}
    (h : Triangular p X (fun V => V.index * m V) (fun b => size p (a-b)))
    (V : Subgroup G) :
    m V = (p ^ (a - height p G) - 1) * size p (a - height p V - 1) := by
  have hh : IntervalMarks p X ⊤ (fun V : Subgroup G => V.relIndex ⊤ * m V)
      (fun b => size p (a-b)) := by
    intro U hu
    simpa only [interval,le_top,and_true,Subgroup.relIndex_top_right] using
      h U (supported_down ht hu)
  simpa only [top_level] using affine_rule ht (by rwa [top_level]) (le_top : V ≤ ⊤) hh

theorem Copies.affine (ht : Supported (⊤ : Subgroup G) X p)
    (ha : height p G < a) (h : Copies p X Q (fun b => size p (a-b)))
    (V : Subgroup G) :
    multiplicity Q V = (p ^ (a - height p G) - 1) * size p (a - height p V - 1) := by
  apply affine_top ht ha _ V
  intro U hu
  simpa only [weight,full_weyl ht] using h.triangular (fun i => supported_down ht le_top) U hu

/-- For a proper restriction to an elementary group, conjugacy means equality. -/
theorem affine_regular (he : Source.Elementary G p) (ha : height p G < a)
    (h : Copies p G Q (fun b => size p (a-b))) (V : Subgroup G) :
    Fintype.card {i // Q i = V} =
      (p ^ (a - height p G) - 1) * size p (a - height p V - 1) := by
  have ht := supported_regular he
  simpa only [multiplicity,conjugate_eq ht] using h.affine ht ha V

end
end CommutingLifts.LieVertices.Counting
