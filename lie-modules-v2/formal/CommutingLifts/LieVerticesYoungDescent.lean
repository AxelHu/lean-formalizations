module

public import CommutingLifts.LieVerticesYoungGradeCompression
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite bounded word sets make weighted elimination terminate
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

def bounded (w : A → Multiset D) (N : ℕ) := {v : List A | (degree w v).card ≤ N}

def inflate (x : A) : List (Rest x) → List A
  | [] => []
  | b :: v => List.replicate b.2 x ++ b.1.val :: inflate x v

def readRuns (x : A) : ℕ → List A → List (Rest x)
  | _, [] => []
  | i, a :: v =>
    if h : a = x then readRuns x (i+1) v else (⟨a,h⟩,i) :: readRuns x 0 v

theorem read_replicate (x : A) (u : List A) (i k : ℕ) :
    readRuns x i (List.replicate k x ++ u) = readRuns x (i+k) u := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,readRuns,dite_eq_left rfl,ih]
    congr 1
    omega

theorem read_inflate (x : A) (v : List (Rest x)) : readRuns x 0 (inflate x v) = v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [inflate,read_replicate,zero_add,readRuns,dite_eq_right b.1.property,ih]

theorem inflate_injective (x : A) : Function.Injective (inflate x) :=
  Function.LeftInverse.injective (read_inflate x)

theorem inflate_misses (x : A) (v : List (Rest x)) : inflate x v ≠ [x] := by
  cases v with
  | nil => simp [inflate]
  | cons b v =>
    have h : b.1.val ∈ inflate x (b :: v) := by simp [inflate]
    intro he
    rw [he,List.mem_singleton] at h
    exact b.1.property h

theorem inflate_degree (w : A → Multiset D) (v : List (Rest x)) :
    degree w (inflate x v) = degree (newWeight w x) v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [inflate,degree_append,degree_replicate,degree_cons,ih,degree_cons,
      newWeight,add_assoc]

theorem bounded_rest (x : A) (hf : (bounded w N).Finite) :
    (bounded (newWeight w x) N).Finite := by
  refine Set.Finite.of_injOn ?_ (inflate_injective x).injOn hf
  intro v hv
  change (degree w (inflate x v)).card ≤ N
  rwa [inflate_degree]

theorem bounded_lt (hf : (bounded w N).Finite) (hx : (w x).card ≤ N) :
    (bounded (newWeight w x) N).ncard < (bounded w N).ncard := by
  rw [← Set.ncard_image_of_injective _ (inflate_injective x)]
  refine Set.ncard_lt_ncard ⟨?_,?_⟩ hf
  · rintro _ ⟨v,hv,rfl⟩
    change (degree w (inflate x v)).card ≤ N
    rwa [inflate_degree]
  intro ht
  have hm : [x] ∈ bounded w N := by simpa only [bounded,Set.mem_ofPred_eq,
    degree_cons,degree_nil,add_zero] using hx
  obtain ⟨v,_,he⟩ := ht hm
  exact inflate_misses x v he

theorem piece_finite (K : Type) [Field K] (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    FiniteDimensional K (piece K w α) := by
  have h : {v : List A | degree w v = α}.Finite := hf.subset (by
    intro v hv
    change degree w v = α at hv
    change (degree w v).card ≤ N
    rwa [hv])
  have : FiniteDimensional K (homogeneous K w α) :=
    FiniteDimensional.span_of_finite K (h.image _)
  exact Submodule.finiteDimensional_of_le inf_le_left

end
end CommutingLifts.LieVertices.Young
