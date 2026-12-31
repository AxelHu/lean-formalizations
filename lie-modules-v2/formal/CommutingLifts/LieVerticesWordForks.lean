module
public import CommutingLifts.LieVerticesWordPivot

/-!
# A unimodular two-root system for multilinear Lie words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [CommRing K]


open Submodule

structure Cut (a b : A) (s : List A) where
  x : List A
  y : List A
  all : ((a :: x) ++ (b :: y)).Perm s

namespace Cut

variable {a b : A} {s : List A}

@[ext] theorem ext {i j : Cut a b s} (hx : i.x = j.x) (hy : i.y = j.y) : i = j := by
  cases i; cases j
  simp_all

def address (i : Cut a b s) : { l // l ∈ s.permutations } × Fin (s.length + 1) :=
  (⟨_, List.mem_permutations.mpr i.all⟩,
    ⟨i.x.length, by
      have h := i.all.length_eq
      simp only [List.length_append,List.length_cons] at h
      omega⟩)

instance fin : Finite (Cut a b s) := by
  apply Finite.of_injective address
  intro i j h
  have he : (a :: i.x) ++ (b :: i.y) = (a :: j.x) ++ (b :: j.y) :=
    congrArg (fun v => v.1.val) h
  have hl : i.x.length = j.x.length := congrArg (fun v => v.2.val) h
  obtain ⟨hx,hy⟩ := List.append_inj he (by simp [hl])
  exact ext (List.cons.inj hx).2 (List.cons.inj hy).2

instance finiteCuts : Fintype (Cut a b s) := Fintype.ofFinite _

def vec (K : Type) [CommRing K] (i : Cut a b s) : W K A := fork K a b i.x i.y

theorem spans : span K (Set.range (vec K (a := a) (b := b) (s := s))) = pairsSpan K a b s := by
  unfold pairsSpan
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.x,i.y,i.all,rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨⟨x,y,h⟩,rfl⟩

theorem independent (h : s.Nodup) :
    LinearIndependent K (vec K (a := a) (b := b) (s := s)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  by_contra hj
  let r := univ.filter fun i => f i ≠ 0
  obtain ⟨i,hi,hm⟩ := exists_min_image r (fun i => i.x.length) ⟨j,mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have dne := (mem_filter.mp hi).2
  have e := congrArg (atWord ((a :: i.x) ++ (b :: i.y))) hf
  rw [map_sum,map_zero,Fintype.sum_eq_single i] at e
  · rw [map_smul, vec, pivot (i.all.symm.nodup h) le_rfl, ite_eq_left ⟨rfl,rfl⟩,
        smul_eq_mul,mul_one] at e
    exact dne e
  · intro k hk
    by_cases he : f k = 0
    · rw [he, zero_smul, map_zero]
    have hl := hm k (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [map_smul,vec,pivot (k.all.symm.nodup h) hl,
      ite_eq_right (fun he => hk (ext he.1 he.2)),smul_zero]

theorem coefficients {v : W K A} (hv : v ∈ pairsSpan K a b s) :
    ∃ f : Cut a b s → K, ∑ i, f i • i.vec K = v := by
  rw [← spans] at hv
  exact (mem_span_range_iff_exists_fun K).mp hv

theorem unique (h : s.Nodup) {f g : Cut a b s → K}
    (e : ∑ i, f i • i.vec K = ∑ i, g i • i.vec K) : f = g := by
  have he : ∑ i, (f i - g i) • i.vec K = 0 := by
    simp only [sub_smul,sum_sub_distrib,e,sub_self]
  exact funext fun i => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp (independent h)) _ he i)

end Cut

end Word

end LieVertices

end
end CommutingLifts
