module
public import CommutingLifts.LieVerticesRealize

/-!
# Existence of complete primitive decompositions by descent on actual ranges
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem range_strict {e x : Module.End R M} (h : Inside e x)
    (hi : IsIdempotentElem x) (hne : x ≠ e) : x.range < e.range := by
  constructor
  · rintro v ⟨u, rfl⟩
    exact ⟨x u, LinearMap.congr_fun h.1 u⟩
  · intro he
    apply hne
    apply LinearMap.ext
    intro u
    obtain ⟨v, hv⟩ := he (LinearMap.mem_range_self e u)
    calc
      x u = x (e u) := (LinearMap.congr_fun h.2 _).symm
      _ = e u := by rw [← hv]; exact LinearMap.congr_fun hi.eq _

theorem split_difference {A : Type} [Ring A] {e x : A} (he : IsIdempotentElem e)
    (h : Inside e x) (hi : IsIdempotentElem x) (hn : x ≠ 0) :
    Inside e (e - x) ∧ IsIdempotentElem (e - x) ∧ e - x ≠ e ∧
      x * (e - x) = 0 ∧ (e - x) * x = 0 := by
  have hy : Inside e (e - x) := ⟨by rw [mul_sub, he.eq, h.1], by rw [sub_mul, he.eq, h.2]⟩
  have hz : x * (e - x) = 0 := by rw [mul_sub, h.2, hi.eq, sub_self]
  refine ⟨hy, ?_, fun h' => hn (sub_eq_self.mp h'), hz, ?_⟩
  · change (e - x) * (e - x) = e - x
    rw [sub_mul, hy.1, hz, sub_zero]
  · rw [sub_mul, h.1, hi.eq, sub_self]

structure Decomposition {A : Type} [Ring A] (e : A) (ι : Type) [Fintype ι] where
  p : ι → A
  prim : ∀ i, Primitive (p i)
  orthogonal : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = e

namespace Decomposition

variable {A B : Type} [Ring A] [Ring B] {e x y : A} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inside (s : Decomposition e ι) (i : ι) : Inside e (s.p i) := by
  apply (congrArg (fun a => Inside a (s.p i)) s.total).mp
  constructor
  · rw [sum_mul, sum_eq_single_of_mem i (mem_univ i) (fun j _ h => s.orthogonal j i h),
      (s.prim i).idem.eq]
  · rw [mul_sum, sum_eq_single_of_mem i (mem_univ i) (fun j _ h => s.orthogonal i j h.symm),
      (s.prim i).idem.eq]

def map (s : Decomposition e ι) (f : A ≃+* B) : Decomposition (f e) ι where
  p i := f (s.p i)
  prim i := primitive_map f (s.prim i)
  orthogonal i j h := by rw [← map_mul, s.orthogonal i j h, map_zero]
  total := by rw [← map_sum, s.total]

theorem between (s : Decomposition x ι) (t : Decomposition y κ) (h : x * y = 0)
    (i : ι) (j : κ) : s.p i * t.p j = 0 := by
  calc
    _ = s.p i * x * (y * t.p j) := by rw [(s.inside i).2, (t.inside j).1]
    _ = 0 := by rw [mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]

def add (s : Decomposition x ι) (t : Decomposition y κ) (h : x * y = 0) (h' : y * x = 0) :
    Decomposition (x + y) (ι ⊕ κ) where
  p := Sum.elim s.p t.p
  prim := by rintro (i | j); exact s.prim i; exact t.prim j
  orthogonal := by
    rintro (i | i) (j | j) hn
    · exact s.orthogonal i j (mt (congrArg Sum.inl) hn)
    · exact s.between t h i j
    · exact t.between s h' i j
    · exact t.orthogonal i j (mt (congrArg Sum.inr) hn)
  total := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) s.total t.total

end Decomposition

theorem decompose [IsArtinian R M] {e : Module.End R M} (he : IsIdempotentElem e) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Decomposition e ι) := by
  have wf : WellFounded (fun a b : Module.End R M => a.range < b.range) :=
    InvImage.wf (fun a : Module.End R M => a.range) wellFounded_lt
  induction e using wf.induction with
  | h e ih =>
    by_cases hz : e = 0
    · subst e
      exact ⟨Empty, inferInstance, ⟨⟨fun i => Empty.elim i, fun i => Empty.elim i, fun i => Empty.elim i,
        by simp⟩⟩⟩
    by_cases hp : Primitive e
    · exact ⟨Unit, inferInstance, ⟨⟨fun _ => e, fun _ => hp,
        fun i j h => (h (Subsingleton.elim _ _)).elim, by simp⟩⟩⟩
    have hex : ∃ x, Inside e x ∧ IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ e := by
      by_contra! hn
      exact hp ⟨hz, he, hn⟩
    obtain ⟨x, hx, hi, h0, hne⟩ := hex
    obtain ⟨hy, hj, hyne, hxy, hyx⟩ := split_difference he hx hi h0
    obtain ⟨ι, iι, ⟨s⟩⟩ := ih x (range_strict hx hi hne) hi
    obtain ⟨κ, iκ, ⟨t⟩⟩ := ih (e-x) (range_strict hy hj hyne) hj
    exact ⟨ι ⊕ κ, inferInstance, ⟨by
      simpa only [add_sub_cancel] using s.add t hxy hyx⟩⟩

end Actual

end LieVertices

end
end CommutingLifts
