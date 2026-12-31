module
public import CommutingLifts.LieVerticesSplitSymActual

/-!
# An element of the group algebra isolating one simple head.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin
namespace Labels

variable {A P D V : Type} [Ring A]
    [AddCommGroup P] [Module A P] [AddCommGroup D] [Module A D] [IsSimpleModule A D]
    [AddCommGroup V] [Module A V] [IsSimpleModule A V]
    {f : P →ₗ[A] D} (c : Head.Cover f)

include c in
omit [IsSimpleModule A D] in
theorem factor_head (g : P →ₗ[A] V) : f.ker ≤ g.ker := by
  by_contra h
  have hn : g.comp f.ker.subtype ≠ 0 :=
    fun e => h (fun x hx => LinearMap.congr_fun e (⟨x,hx⟩ : f.ker))
  have hs : Function.Surjective (f.comp g.ker.subtype) := by
    intro y
    obtain ⟨p,rfl⟩ := c.onto y
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_ne_zero hn (g p)
    have he : g v.val = g p := hv
    exact ⟨⟨p-v.val,by rw [LinearMap.mem_ker,map_sub,he,sub_self]⟩,
      show f (p-v.val) = f p by rw [map_sub,LinearMap.mem_ker.mp v.property,sub_zero]⟩
  have eg : g = 0 := LinearMap.ker_eq_top.mp (c.minimal _ hs)
  exact hn (by rw [eg,LinearMap.zero_comp])

include c in
theorem off_head (g : P →ₗ[A] V) (h : ¬ Nonempty (D ≃ₗ[A] V)) : g = 0 := by
  let a : D →ₗ[A] V := f.liftOfSurjective c.onto ⟨g,factor_head c g⟩
  have ha (x : P) : a (f x) = g x := by simp [a]
  by_contra hg
  have hn : a ≠ 0 := fun eq => hg (LinearMap.ext fun x =>
    (ha x).symm.trans (LinearMap.congr_fun eq (f x)))
  exact h ⟨LinearEquiv.ofBijective a ⟨LinearMap.injective_of_ne_zero hn,
    LinearMap.surjective_of_ne_zero hn⟩⟩

variable (s : Retract A A P)
def marker := s.i (s.r 1)

theorem left_generator (y : P) : s.i y • s.r 1 = y := by
  rw [← map_smul, smul_eq_mul, mul_one,s.left]

include c in
theorem marked_nonzero : f (s.r 1) ≠ 0 := by
  intro hz
  apply Head.nonzero c
  apply LinearMap.ext
  intro x
  have h := congrArg f (left_generator s x)
  rw [map_smul,hz,smul_zero] at h
  exact h.symm

include c in
theorem off_marker (h : ¬ Nonempty (D ≃ₗ[A] V)) (v : V) : marker s • v = 0 :=
  LinearMap.congr_fun (off_head c ((LinearMap.toSpanSingleton A V v).comp s.i) h) (s.r 1)

end Labels

end LieVertices

end
end CommutingLifts
