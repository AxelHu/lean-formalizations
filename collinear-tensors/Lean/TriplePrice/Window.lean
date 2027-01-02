module
public import TriplePrice.Crossing

/-!
# Crossing a weighted diagonal at a residue threshold

The lattice, the diagonal map and the subspace after reduction are
defined here on their actual coordinates. Prefix membership is encoded
by integrality of the inverse scaling there and strict divisibility on
the complement, so a numerical valuation need not be chosen.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module
open scoped Classical
variable {R k F I : Type*}

/-- Restrict to the chosen coordinates. -/
def prefixMap (A : Type*) [CommRing A] (J : Finset I) :
    (I → A) →ₗ[A] (J → A) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The part of a subspace supported on a set of coordinates. -/
def supported [Field k] (V : Submodule k (I → k)) (J : Finset I) :
    Submodule k (I → k) where
  carrier := {x | x ∈ V ∧ ∀ i ∉ J, x i = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨V.add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨V.smul_mem _ hx.1, fun i hi => by simp [hx.2 i hi]⟩

variable [CommRing R] [Field k] [Field F] [Algebra R F]
    (σ : R →+* k) [RingHomSurjective σ]

def scaledLift (R : Type*) [CommRing R] [Algebra R F] (I : Type*) (t : F) :
    (I → R) →ₗ[R] (I → F) where
  toFun x i := t * algebraMap R F (x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by
    ext i
    simp [Algebra.smul_def, mul_left_comm]

def actDiag (R : Type*) [CommRing R] [Algebra R F] (d : I → F) :
    (I → F) →ₗ[R] (I → F) where
  toFun x i := d i * x i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' a x := by
    ext i
    simp [Algebra.smul_def, mul_left_comm]

/-- If v(t) is the desired threshold this is red((1/t) L ∩ O^I). -/
def window (L : Submodule R (I → F)) (t : F) : Submodule k (I → k) :=
  (L.comap (scaledLift R I t)).map (reduceVec σ I)

theorem window_mono {L M : Submodule R (I → F)} (h : L ≤ M) (t : F) :
    window σ L t ≤ window σ M t := Submodule.map_mono (Submodule.comap_mono h)

/-- Increasing the threshold preserves all available residue directions. -/
theorem window_shift (L : Submodule R (I → F)) (t : F) (u : R) :
    window σ L t ≤ window σ L (t * algebraMap R F u) := by
  apply Submodule.map_mono
  intro x hx
  change scaledLift R I (t * algebraMap R F u) x ∈ L
  have he : scaledLift R I (t * algebraMap R F u) x = u • scaledLift R I t x := by
    funext i
    change t * algebraMap R F u * algebraMap R F (x i) =
      u • (t * algebraMap R F (x i))
    rw [Algebra.smul_def, mul_comm t, mul_assoc]
  rw [he]
  exact L.smul_mem u hx

theorem supported_mono {U V : Submodule k (I → k)} (h : U ≤ V) (J : Finset I) :
    supported U J ≤ supported V J := fun _ hx => ⟨h hx.1, hx.2⟩

variable [PreValuationRing R] [Fintype I]

/-- Prefix transfer, with c the shift at the last retained level.
On J, c / d_i is integral. Outside J, d_i / c has zero residue. -/
theorem window_cross (L : Submodule R (I → F)) (t c : F) (d : I → F) (J : Finset I)
    (r : I → R) (hp : ∀ i ∈ J, d i * algebraMap R F (r i) = c)
    (hq : ∀ i ∉ J, d i = c * algebraMap R F (r i) ∧ σ (r i) = 0) :
    finrank k ((window σ L t).map (prefixMap k J)) ≤
      finrank k (supported (window σ (L.map (actDiag R d)) (t * c)) J) := by
  let U := L.comap (scaledLift R I t)
  let W := supported (window σ (L.map (actDiag R d)) (t * c)) J
  have eq : (window σ L t).map (prefixMap k J) =
      (U.map (prefixMap R J)).map (reduceVec σ J) := by
    rw [window, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [eq]
  refine le_trans ?_ (W.finrank_map_le (prefixMap k J))
  apply crossing_diagonal σ U (prefixMap R J) (fun j => r j.val)
  intro x hx y hy
  let z : I → R := fun i => if h : i ∈ J then y ⟨i,h⟩ else r i * x i
  have hem : actDiag R d (scaledLift R I t x) = scaledLift R I (t * c) z := by
    funext i
    change d i * (t * algebraMap R F (x i)) = t * c * algebraMap R F (z i)
    by_cases hi : i ∈ J
    · have hyi : x i = r i * y ⟨i,hi⟩ := hy ⟨i,hi⟩
      rw [hyi, map_mul, mul_left_comm (d i), ← mul_assoc (d i), hp i hi]
      simp only [z, dite_eq_left hi, mul_assoc]
    · rw [(hq i hi).1]
      simp only [z, dite_eq_right hi, map_mul]
      ac_rfl
  refine ⟨reduceVec σ I z, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨z, ⟨_, hx, hem⟩, rfl⟩
  · intro i hi
    change σ (z i) = 0
    simp [z, hi, (hq i hi).2]
  · funext j
    change σ (z j.val) = σ (y j)
    simp [z, j.property]

/-- A later common threshold may be used for every prefix in a bucket. -/
theorem window_cross_le (L : Submodule R (I → F)) (t c : F) (d : I → F) (J : Finset I)
    (r : I → R) (hp : ∀ i ∈ J, d i * algebraMap R F (r i) = c)
    (hq : ∀ i ∉ J, d i = c * algebraMap R F (r i) ∧ σ (r i) = 0)
    (u : R) {W : Submodule k (I → k)}
    (h : window σ (L.map (actDiag R d)) (t * c * algebraMap R F u) ≤ W) :
    finrank k ((window σ L t).map (prefixMap k J)) ≤ finrank k (supported W J) :=
  (window_cross σ L t c d J r hp hq).trans
    (Submodule.finrank_mono (supported_mono ((window_shift σ _ _ u).trans h) J))

end TriplePrice
