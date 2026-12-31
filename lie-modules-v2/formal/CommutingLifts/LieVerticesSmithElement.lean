module

public import CommutingLifts.LieVerticesSmallProjective
public import CommutingLifts.LieVerticesSmithRank

/-!
# The integral Dynkin element and its scalar extensions

Use the same cycle permutations and the same product order as the
field-valued definition. The scalar change takes each basis group
element to itself. In particular it intertwines right multiplication.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Dynkin Submodule

variable {G : Type} [Group G]

abbrev A (R G : Type) [CommRing R] [Group G] := MonoidAlgebra R G

def coeffMap (K : Type) [Field K] (G : Type) [Group G] :
    A ℤ G →+* A K G := mapRingHom G (Int.castRingHom K)

def cast (K : Type) [Field K] (G : Type) [Group G] :
    A ℤ G →ₗ[ℤ] A K G := (coeffMap K G).toAddMonoidHom.toIntLinearMap

variable (K : Type) [Field K]

theorem cast_basis (g : G) :
    cast K G (MonoidAlgebra.basis G ℤ g) = MonoidAlgebra.basis G K g := by
  rw [basis_apply,basis_apply]
  change mapRingHom G (Int.castRingHom K) (single g 1) = _
  rw [mapRingHom_single,map_one]

theorem group_extension (G : Type) [Group G] [Fintype G] : Extension K (cast K G) := by
  constructor
  · rw [← (MonoidAlgebra.basis G K).span_eq]
    apply span_mono
    rintro _ ⟨g,rfl⟩
    exact ⟨_,cast_basis K g⟩
  · rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℤ),
      finrank_eq_card_basis (MonoidAlgebra.basis G K)]

def initialProduct (R : Type) [CommRing R] (n : ℕ) : ℕ → A R (Sn n)
  | 0 => 1
  | m+1 => initialProduct R n m * (1 - of R _ (cycle n (m+2)))

def element (R : Type) [CommRing R] (n : ℕ) : A R (Sn n) := initialProduct R n (n-1)

theorem agrees (n m : ℕ) : initialProduct K n m = omegaAux K n m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [initialProduct,omegaAux,ih]

theorem cast_initialProduct (n m : ℕ) : coeffMap K (Sn n) (initialProduct ℤ n m) = initialProduct K n m := by
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    rw [initialProduct,map_mul,ih,map_sub,map_one,initialProduct]
    congr 2
    rw [of_apply,of_apply]
    unfold coeffMap
    rw [mapRingHom_single,map_one]

theorem cast_element (n : ℕ) : coeffMap K (Sn n) (element ℤ n) = omegaElement K n :=
  (cast_initialProduct K n (n-1)).trans (agrees K n (n-1))

abbrev right {R : Type} [CommRing R] (w : A R G) := LinearMap.mulRight R w

theorem cast_intertwines (n : ℕ) (x : A ℤ (Sn n)) :
    right (omegaElement K n) (cast K _ x) = cast K _ (right (element ℤ n) x) := by
  change coeffMap K _ x * _ = coeffMap K _ (x * _)
  rw [map_mul,cast_element]

theorem right_image (n : ℕ) :
    (right (omegaElement K n)).range = (lie K n).restrictScalars K := by
  ext z
  change (∃ x, x * omegaElement K n = z) ↔ z ∈ span (GroupRing K n) {omegaElement K n}
  exact mem_span_singleton.symm

theorem right_rank {n : ℕ} (hn : 1 ≤ n) :
    finrank K (right (omegaElement K n)).range = (n-1).factorial := by
  rw [right_image]
  exact Small.dimension K hn

end
end CommutingLifts.LieVertices.Smith
