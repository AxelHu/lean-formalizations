import ReplacementDrift
import Mathlib.LinearAlgebra.Projection
import OperatorGrowth

/-! ### WordEnds -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I : Type*}

open scoped Classical in
def ends (w : List I) := (w.inits ++ w.tails).toFinset

theorem ends_mem {u w : List I} :
    u ∈ ends w ↔ u <+: w ∨ u <:+ w := by
  classical
  simp only [ends,List.mem_toFinset,List.mem_append,List.mem_inits,List.mem_tails]

theorem ends_nz (w : List I) : (ends w).Nonempty :=
  ⟨[],ends_mem.mpr (Or.inl List.nil_prefix)⟩

/-- A single random variable controls all prefixes and all suffixes. -/
def edge (f : List I → ℝ) (w : List I) :=
  (ends w).sup' (ends_nz w) (fun u => max (f u) 0)

theorem edge_basic (f : List I → ℝ) {u w : List I} (h : u <+: w ∨ u <:+ w) :
    max (f u) 0 ≤ edge f w := le_sup' (fun v => max (f v) 0) (ends_mem.mpr h)

theorem edge_nn (f : List I → ℝ) (w) : 0 ≤ edge f w :=
  (le_max_right _ _).trans (edge_basic f (Or.inl (List.prefix_refl w)))

theorem edge_front (f : List I → ℝ) {u w} (h : u <+: w) : f u ≤ edge f w :=
  (le_max_left _ _).trans (edge_basic f (Or.inl h))

theorem edge_back (f : List I → ℝ) {u w} (h : u <:+ w) : f u ≤ edge f w :=
  (le_max_left _ _).trans (edge_basic f (Or.inr h))

theorem edge_whole (f : List I → ℝ) (w) : f w ≤ edge f w :=
  edge_front f (List.prefix_refl w)

theorem edge_one (f : List I → ℝ) (zero : f [] = 0)
    {w : List I} (hw : w.length = 1) : edge f w ≤ max (f w) 0 := by
  apply (sup'_le_iff _ _).mpr
  intro u hu
  have alt : ∀ x y : List I, x ++ y = w → x = [] ∧ y = w ∨ x = w ∧ y = [] := by
    intro x y e
    subst w
    rw [List.length_append] at hw
    rcases Nat.eq_zero_or_pos x.length with a|a
    · simp [List.length_eq_zero_iff.mp a]
    have b : y.length = 0 := by omega
    simp [List.length_eq_zero_iff.mp b]
  have h : u = [] ∨ u = w := by
    rcases ends_mem.mp hu with ⟨v,h⟩|⟨v,h⟩
    · rcases alt u v h with e|e
      · exact Or.inl e.1
      · exact Or.inr e.1
    rcases alt v u h with e|e
    · exact Or.inr e.2
    · exact Or.inl e.2
  rcases h with rfl|rfl
  · simp [zero]
  exact le_rfl

theorem edge_split {f : List I → ℝ} (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (u v : List I) :
    edge f (u++v) ≤ max (edge f u) (edge f v) + max (max (f u) 0) (max (f v) 0) := by
  let E := max (edge f u) (edge f v)
  let B := max (max (f u) 0) (max (f v) 0)
  have eu : edge f u ≤ E := le_max_left _ _
  have ev : edge f v ≤ E := le_max_right _ _
  have bu : f u ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have bv : f v ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have nb : 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  apply (sup'_le_iff _ _).mpr
  intro w hw
  refine max_le ?_ (add_nonneg ((edge_nn f _).trans eu) nb)
  rcases ends_mem.mp hw with ⟨x,h⟩|⟨x,h⟩
  · rcases List.append_eq_append_iff.mp h with ⟨l,k,_⟩|⟨l,ha,hb⟩
    · exact (edge_front f ⟨l,k.symm⟩).trans (eu.trans (le_add_of_nonneg_right nb))
    rw [ha]
    exact (sub u l).trans ((add_le_add bu ((edge_front f ⟨x,hb.symm⟩).trans ev)).trans_eq
      (add_comm B E))
  · rcases List.append_eq_append_iff.mp h with ⟨l,k,q⟩|⟨l,_,k⟩
    · rw [q]
      exact (sub l v).trans (add_le_add ((edge_back f ⟨x,k.symm⟩).trans eu) bv)
    exact (edge_back f ⟨l,k.symm⟩).trans (ev.trans (le_add_of_nonneg_right nb))

end Passage
end FlagRecovery.Barrier
end

/-! ### DyadicEnds -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I : Type*} {f : List I → ℝ}

theorem edge_four (sub : ∀ u v, f (u++v) ≤ f u + f v) (u v : List I) :
    cost4 (edge f) (u++v) ≤
      3/2*(cost4 (edge f) u + cost4 (edge f) v) + 2000*(cost4 f u + cost4 f v) := by
  have mx (a b : ℝ) : max a b ^ 4 ≤ a^4 + b^4 := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  simp only [cost4,max_eq_left (edge_nn f _)]
  have k := pow_le_pow_left₀ (edge_nn f _) (edge_split sub u v) 4
  exact (k.trans front_four).trans (add_le_add
    (mul_le_mul_of_nonneg_left (mx _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (mx _ _) (by norm_num)))

variable [Fintype I] {p : Law I} {K : ℝ}

theorem Law.two_halves (p : Law I) (n : ℕ)
    (F G : List I → ℝ) (h : ∀ u v, F (u++v) ≤ G u + G v) :
    p.avg (n+n) F ≤ 2 * p.avg n G := by
  rw [Law.avg_append]
  have e : p.avg n (fun u => G u + p.avg n G) = 2 * p.avg n G := by
    rw [Law.avg_add,Law.avg_const,two_mul]
  refine (p.avg_mono fun u _ => ?_).trans_eq e
  have k := p.avg_mono (n := n) (F := fun v => F (u++v)) (G := fun v => G u + G v)
    (fun v _ => h u v)
  rwa [Law.avg_add,Law.avg_const] at k

/-- Control all prefix and suffix costs simultaneously without a union
    bound over the n possible lengths. Only 3 of 4 units are spent on
    the child maxima, so there is room for the two full half-words. -/
theorem Fourth.maximal (h : Fourth p f K) (hk : 0 ≤ K) (zero : f [] = 0)
    (sub : ∀ u v, f (u++v) ≤ f u + f v) :
    Fourth p (edge f) (4000*K) := by
  intro j
  induction j with
  | zero =>
    have k := h 0
    rw [pow_zero] at k ⊢
    have l : p.avg 1 (cost4 (edge f)) ≤ p.avg 1 (cost4 f) := by
      apply p.avg_mono
      intro w hw
      simp only [cost4,max_eq_left (edge_nn f _)]
      exact pow_le_pow_left₀ (edge_nn f _) (edge_one f zero hw) 4
    refine (l.trans k).trans ?_
    gcongr
    exact le_mul_of_one_le_left hk (by norm_num)
  | succ j ih =>
    let n := 2^j
    let g (u : List I) := 3/2*cost4 (edge f) u + 2000*cost4 f u
    have hh := p.two_halves n (cost4 (edge f)) g (fun u v => by
      unfold g
      linarith [edge_four sub u v])
    unfold g at hh
    rw [Law.avg_add,Law.avg_smul,Law.avg_smul] at hh
    rw [show (2:ℕ)^(j+1)=n+n from by rw [pow_succ,Nat.mul_two]]
    push_cast
    have k := h j
    change p.avg n (cost4 (edge f)) ≤ 4000*K*(n:ℝ)^2 at ih
    change p.avg n (cost4 f) ≤ K*(n:ℝ)^2 at k
    linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### ExtensionData -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

/-- A linear splitting of the underlying vector space. Only the first
    summand must be invariant. -/
structure Extension (T : I → V →L[ℝ] V) (R : I → X →L[ℝ] X)
    (Q : I → Y →L[ℝ] Y) where
  fst : V →L[ℝ] X
  snd : V →L[ℝ] Y
  left : X →L[ℝ] V
  right : Y →L[ℝ] V
  left_id : ∀ x, fst (left x) = x
  right_id : ∀ y, snd (right y) = y
  split : ∀ v, left (fst v) + right (snd v) = v
  on_left : ∀ i x, T i (left x) = left (R i x)
  on_right : ∀ i v, snd (T i v) = Q i (snd v)

namespace Extension

variable (e : Extension T R Q)

theorem restricts (w : List I) (x : X) :
    prodOp T w (e.left x) = e.left (prodOp R w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change prodOp T w (T i (e.left x)) = _
    rw [e.on_left,ih]
    rfl

theorem descends (w : List I) (v : V) :
    e.snd (prodOp T w v) = prodOp Q w (e.snd v) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    change e.snd (prodOp T w (T i v)) = _
    rw [ih,e.on_right]
    rfl

theorem grouped_extension (k : ℕ) (e : Extension T R Q) :
    Nonempty (Extension (grouped T k) (grouped R k) (grouped Q k)) :=
  ⟨⟨e.fst,e.snd,e.left,e.right,e.left_id,e.right_id,e.split,
    fun _ _ => e.restricts _ _,fun _ _ => e.descends _ _⟩⟩

include e

theorem inj_left (h : ∀ i, Function.Injective (T i)) (i : I) :
    Function.Injective (R i) := by
  intro x y eq
  have k : T i (e.left x) = T i (e.left y) := by rw [e.on_left,e.on_left,eq]
  simpa only [e.left_id] using congrArg e.fst (h i k)

theorem inj_right [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]
    (h : ∀ i, Function.Injective (T i)) (i : I) : Function.Injective (Q i) := by
  apply (LinearMap.injective_iff_surjective (f := (Q i).toLinearMap)).mpr
  intro y
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective
    (f := (T i).toLinearMap)).mp (h i) (e.right y)
  change T i v = e.right y at hv
  exact ⟨e.snd v,show Q i (e.snd v) = y by rw [← e.on_right,hv,e.right_id]⟩

theorem compare_norms :
    ∃ C ≥ 1, ∀ w, ‖prodOp R w‖ ≤ C*‖prodOp T w‖ ∧
                  ‖prodOp Q w‖ ≤ C*‖prodOp T w‖ := by
  let C := 1 + ‖e.fst‖ * ‖e.left‖ + ‖e.snd‖ * ‖e.right‖
  have le1 : 1 ≤ C := by
    unfold C
    linarith [mul_nonneg (norm_nonneg e.fst) (norm_nonneg e.left),
      mul_nonneg (norm_nonneg e.snd) (norm_nonneg e.right)]
  have l : ‖e.fst‖ * ‖e.left‖ ≤ C := by
    unfold C; linarith [mul_nonneg (norm_nonneg e.snd) (norm_nonneg e.right)]
  have r : ‖e.snd‖ * ‖e.right‖ ≤ C := by
    unfold C; linarith [mul_nonneg (norm_nonneg e.fst) (norm_nonneg e.left)]
  refine ⟨C,le1,fun w => ⟨?_,?_⟩⟩
  · have eq : prodOp R w = e.fst.comp ((prodOp T w).comp e.left) := by
      ext x; simp only [ContinuousLinearMap.comp_apply,e.restricts,e.left_id]
    rw [eq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ ‖e.fst‖*(‖prodOp T w‖*‖e.left‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.fst‖*‖e.left‖)*‖prodOp T w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right l (norm_nonneg _)
  · have eq : prodOp Q w = e.snd.comp ((prodOp T w).comp e.right) := by
      ext y; simp only [ContinuousLinearMap.comp_apply,e.descends,e.right_id]
    rw [eq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ ‖e.snd‖*(‖prodOp T w‖*‖e.right‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.snd‖*‖e.right‖)*‖prodOp T w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right r (norm_nonneg _)

end Extension

end Passage
end FlagRecovery.Barrier
end

/-! ### TriangularSplit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

variable [FiniteDimensional ℝ V]

/-- Choose a linear complement only once. Its projection need not have norm one. -/
theorem extension_of_subspace (sub : ∀ i x, x ∈ U → T i x ∈ U)
    (split : IsCompl U W) :
    ∃ (R : I → U →L[ℝ] U) (Q : I → W →L[ℝ] W), Nonempty (Extension T R Q) := by
  let l : U →L[ℝ] V := U.subtypeL
  let r : W →L[ℝ] V := W.subtypeL
  let a : V →L[ℝ] U := LinearMap.toContinuousLinearMap (U.linearProjOfIsCompl W split)
  let b : V →L[ℝ] W := LinearMap.toContinuousLinearMap (W.linearProjOfIsCompl U split.symm)
  have al (x : U) : a (l x) = x := Submodule.linearProjOfIsCompl_apply_left split x
  have br (x : W) : b (r x) = x := Submodule.linearProjOfIsCompl_apply_left split.symm x
  have ar (x : W) : a (r x) = 0 := Submodule.linearProjOfIsCompl_apply_right split x
  have bl (x : U) : b (l x) = 0 := Submodule.linearProjOfIsCompl_apply_right split.symm x
  have recov (v : V) : l (a v) + r (b v) = v := by
    have hv : v ∈ U ⊔ W := by rw [split.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    change l (a (l ⟨x,hx⟩ + r ⟨y,hy⟩)) + r (b (l ⟨x,hx⟩ + r ⟨y,hy⟩)) = _
    rw [map_add a,map_add b,al,ar,bl,br,add_zero,zero_add]
    rfl
  let R (i : I) : U →L[ℝ] U := a.comp ((T i).comp l)
  let Q (i : I) : W →L[ℝ] W := b.comp ((T i).comp r)
  have first (i : I) (x : U) : T i (l x) = l (R i x) := by
    have hx : T i (l x) ∈ U := sub i x x.property
    exact congrArg l (al ⟨_,hx⟩).symm
  refine ⟨R,Q,⟨⟨a,b,l,r,al,br,recov,first,?_⟩⟩⟩
  intro i v
  calc
    _ = b (T i (l (a v) + r (b v))) := by rw [recov]; rfl
    _ = Q i (b v) := by rw [map_add,map_add,first,bl,zero_add];rfl

theorem split_dims (nz : U ≠ ⊥) (proper : U ≠ ⊤) (split : IsCompl U W) :
    Nontrivial U ∧ Nontrivial W ∧ finrank ℝ U < finrank ℝ V ∧
      finrank ℝ W < finrank ℝ V := by
  have d := Submodule.finrank_add_eq_of_isCompl split
  have u := Submodule.nontrivial_iff_ne_bot.mpr nz
  have low : 0 < finrank ℝ U := finrank_pos_iff.mpr u
  have lt := Submodule.finrank_lt proper
  exact ⟨u,(finrank_pos_iff (R := ℝ)).mp (by omega),lt,by omega⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### ExtensionBound -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

namespace Extension
variable (e : Extension T R Q)

def off (i : I) : Y →L[ℝ] X :=
  e.fst.comp ((T i).comp e.right)

theorem one_right (i : I) (y : Y) :
    T i (e.right y) = e.left (e.off i y) + e.right (Q i y) := by
  have l := e.split (T i (e.right y))
  rw [e.on_right,e.right_id] at l
  exact l.symm

/-- A bound for the extension term with only one switch. Positive powers
    of a scale parameter allow either sign of the requested log slope. -/
theorem walk_right {g C A B : ℝ} (pg : 0 < g) (pc : 0 ≤ C) (pa : 1 ≤ A) (pb : 0 ≤ B)
    (jump : ∀ i, g * ‖e.off i‖ ≤ C) (w : List I) (y : Y)
    (tail : ∀ u v, w = u++v → g^v.length * ‖prodOp R v‖ ≤ A)
    (front : ∀ u v, w = u++v → g^u.length * ‖prodOp Q u y‖ ≤ B) :
    g^w.length * ‖prodOp T w (e.right y)‖ ≤
      (‖e.right‖ + w.length * ‖e.left‖ * C) * A * B := by
  have a0 := zero_le_one.trans pa
  induction w generalizing y B with
  | nil =>
    have f : ‖y‖ ≤ B := by simpa [prodOp] using front [] [] rfl
    simp only [List.length_nil,pow_zero,one_mul,prodOp,ContinuousLinearMap.one_apply,
      Nat.cast_zero,zero_mul,add_zero]
    exact (e.right.le_opNorm y).trans (mul_le_mul
      (le_mul_of_one_le_right (norm_nonneg _) pa) f (norm_nonneg _) (by positivity))
  | cons i w ih =>
    have seed : ‖y‖ ≤ B := by simpa [prodOp] using front [] _ rfl
    have old : g^w.length * ‖prodOp R w‖ ≤ A := tail [i] w rfl
    have front' (u v : List I) (hw : w = u++v) :
        g^u.length * ‖prodOp Q u (Q i y)‖ ≤ B/g := by
      apply (le_div_iff₀ pg).mpr
      have k := front (i::u) v (by rw [hw];rfl)
      rw [List.length_cons,pow_succ] at k
      change g^u.length * g * ‖prodOp Q u (Q i y)‖ ≤ B at k
      linarith
    have h := ih (div_nonneg pb pg.le) (Q i y)
      (fun u v eq => tail (i::u) v (by rw [eq];rfl)) front'
    have first : g^w.length * g * ‖e.left (prodOp R w (e.off i y))‖ ≤
        ‖e.left‖ * C * A * B := by
      calc
        _ ≤ g^w.length * g * (‖e.left‖ * (‖prodOp R w‖ * (‖e.off i‖ * ‖y‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (e.left.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (((prodOp R w).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((e.off i).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
        _ = ‖e.left‖ * (g*‖e.off i‖) * (g^w.length*‖prodOp R w‖) * ‖y‖ := by ring
        _ ≤ _ := by gcongr;exact jump i
    have last := mul_le_mul_of_nonneg_right h pg.le
    rw [mul_assoc _ (B/g) g,div_mul_cancel₀ _ pg.ne'] at last
    rw [List.length_cons,pow_succ,Nat.cast_succ]
    change g^w.length * g * ‖prodOp T w (T i (e.right y))‖ ≤ _
    rw [one_right,map_add,e.restricts]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    linarith

end Extension

end Passage
end FlagRecovery.Barrier
end

/-! ### SubquotientRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

open Filter Topology

variable [Fintype I] {p : Law I} [Nontrivial X] [Nontrivial V]

omit [Fintype I] in
theorem subquotient_log (inj : ∀ i, Function.Injective (T i))
    (ri : ∀ i, Function.Injective (R i))
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ w, ‖prodOp R w‖ ≤ C*‖prodOp T w‖) (w : List I) :
    height (prodOp R w) ≤ Real.log C + height (prodOp T w) := by
  have k := Real.log_le_log (norm_pos_iff.mpr (inj_nonzero (prod_inj ri w))) (h w)
  have pc := zero_lt_one.trans_le hc
  rwa [Real.log_mul pc.ne' (norm_ne_zero_iff.mpr (inj_nonzero (prod_inj inj w)))] at k

omit [Nontrivial X] in
/-- A fixed multiplicative loss, once per product, costs no drift. -/
theorem slow_factor (inj : ∀ i, Function.Injective (T i))
    (slow : NoGrowth p T)
    {C : ℝ} (h : ∀ w, height (prodOp R w) ≤ C + height (prodOp T w)) :
    NoGrowth p R := by
  intro ε he
  obtain ⟨n,hn,k⟩ := slow _ (half_pos he)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C / (n*(ε/2))))
  have pos : 0 < (n:ℝ) := by positivity
  have mm := max_lt_iff.mp hm
  have cm := (div_lt_iff₀ (show 0 < n*(ε/2) by positivity)).mp mm.2
  have mp : 0 < m := by exact_mod_cast mm.1
  have word (N : ℕ) : logmean p R N ≤ C + logmean p T N := by
    have q := p.avg_mono (n := N) (F := fun w => height (prodOp R w))
      (G := fun w => C + height (prodOp T w)) (fun w _ => h w)
    rw [Law.avg_add,Law.avg_const,operator_time,operator_time] at q
    exact q
  have rate (a : ℕ) : logmean p T (n*a) ≤ a*(n*(ε/2)) := by
    induction a with
    | zero => simp [logmean,Chain.time_zero,height]
    | succ a ih =>
      rw [Nat.mul_succ,Nat.cast_succ]
      refine (logmean_subadd (p := p) inj _ _).trans ?_
      change logmean p T n < _ at k
      linarith
  refine ⟨n*m,Nat.mul_pos hn mp,?_⟩
  change logmean p R (n*m) < _
  rw [Nat.cast_mul]
  linarith [rate m,word (n*m)]

end Passage
end FlagRecovery.Barrier
end

/-! ### LogLoss -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I : Type*}

/-- The polynomial number of possible switching sites is harmless. -/
theorem log_four {n : ℝ} (hn : 1 ≤ n) :
    Real.log n ^ 4 ≤ 256 * n^2 := by
  have h := Real.log_nonneg hn
  have k : Real.log n ≤ 4 * Real.exp (Real.log n/4) := by
    linarith [Real.add_one_le_exp (Real.log n/4)]
  refine (pow_le_pow_left₀ h k 4).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  rw [show (↑(4:ℕ):ℝ)*(Real.log n/4) = Real.log n by push_cast;ring,
    Real.exp_log (zero_lt_one.trans_le hn)]
  nlinarith

theorem sum_log_four {x a b c n : ℝ} (hn : 1 ≤ n) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (pc : 0 ≤ c) (h : x ≤ Real.log n + c + a + b) :
    max x 0 ^ 4 ≤ 64 * ((256*n^2 + c^4) + (max a 0 ^ 4 + max b 0 ^ 4)) := by
  have nn := Real.log_nonneg hn
  have bound : max x 0 ≤ (Real.log n+c) + (a+b) :=
    max_le (by linarith) (by positivity)
  refine ((pow_le_pow_left₀ (le_max_right _ _) bound 4).trans add_four).trans ?_
  rw [max_eq_left pa,max_eq_left pb]
  linarith [add_four (x := a) (y := b),add_four (x := Real.log n) (y := c),log_four hn]

variable [Fintype I] {p : Law I}

theorem joined_fourth {f g h : List I → ℝ} {C K L : ℝ}
    (pc : 0 ≤ C) (nf : ∀ w, 0 ≤ f w) (ng : ∀ w, 0 ≤ g w)
    (u : Fourth p f K) (v : Fourth p g L)
    (bound : ∀ w, 0 < w.length → h w ≤ Real.log w.length + C + f w + g w) :
    Fourth p h (64 * (256 + C^4 + K + L)) := by
  intro j
  let n : ℕ := 2^j
  have pos : 0 < n := by unfold n;positivity
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast pos
  have le (w : List I) (hw : w.length = n) :
      cost4 h w ≤ 64 * ((256*(n:ℝ)^2 + C^4) + (cost4 f w + cost4 g w)) := by
    have k := bound w (hw.symm ▸ pos)
    rw [hw] at k
    exact sum_log_four hn (nf _) (ng _) pc k
  refine (p.avg_mono le).trans ?_
  rw [Law.avg_smul,Law.avg_add,Law.avg_const,Law.avg_add]
  have q : p.avg n (cost4 f) ≤ K * (n:ℝ)^2 := u j
  have r : p.avg n (cost4 g) ≤ L * (n:ℝ)^2 := v j
  change _ ≤ _ * (n:ℝ)^2
  linarith [le_mul_of_one_le_right (show 0 ≤ C^4 by positivity) (one_le_pow₀ hn (n := 2))]

end Passage
end FlagRecovery.Barrier
end

/-! ### ExtensionEstimate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

namespace Extension

variable (e : Extension T R Q)

def loss (C : ℝ) :=
  1 + ‖e.left‖ * ‖e.fst‖ + (‖e.right‖ + ‖e.left‖*C) * ‖e.snd‖

theorem loss_ge {C : ℝ} (pc : 0 ≤ C) : 1 ≤ e.loss C := by
  unfold loss
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem walk_est {g C A B : ℝ} (pg : 0 < g) (pc : 0 ≤ C) (pa : 1 ≤ A) (pb : 1 ≤ B)
    (jump : ∀ i, g*‖e.off i‖ ≤ C) (w : List I) (len : 0 < w.length)
    (tail : ∀ u v, w = u++v → g^v.length * ‖prodOp R v‖ ≤ A)
    (front : ∀ u v, w = u++v → g^u.length * ‖prodOp Q u‖ ≤ B) :
    g^w.length * ‖prodOp T w‖ ≤ w.length * e.loss C * A * B := by
  have a0 := zero_le_one.trans pa
  have b0 := zero_le_one.trans pb
  have pL := zero_le_one.trans (e.loss_ge pc)
  have ln : 1 ≤ (w.length:ℝ) := by exact_mod_cast len
  have e' (v : V) : g^w.length * ‖prodOp T w v‖ ≤ w.length * e.loss C * A * B * ‖v‖ := by
    have r := e.walk_right pg pc pa (B := B*(‖e.snd‖*‖v‖)) (by positivity) jump w (e.snd v)
    have fr (u u' : List I) (eq : w = u++u') :
        g^u.length * ‖prodOp Q u (e.snd v)‖ ≤ B * (‖e.snd‖ * ‖v‖) := by
      calc
        _ ≤ g^u.length * (‖prodOp Q u‖ * (‖e.snd‖ * ‖v‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact ((prodOp Q u).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (e.snd.le_opNorm _) (norm_nonneg _))
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (front u u' eq) (by positivity)
    have left_bound :
        g^w.length * ‖e.left (prodOp R w (e.fst v))‖ ≤
        w.length * (‖e.left‖*‖e.fst‖) * A * B * ‖v‖ := by
      calc
        _ ≤ g^w.length * (‖e.left‖ * (‖prodOp R w‖ * (‖e.fst‖ * ‖v‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (e.left.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (((prodOp R w).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (e.fst.le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
        _ = 1 * (‖e.left‖*‖e.fst‖) * (g^w.length * ‖prodOp R w‖) * 1 * ‖v‖ := by ring
        _ ≤ _ := by gcongr; exact tail [] w rfl
    have rr := r tail fr
    have spread := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg e.right) ln)
      (show 0 ≤ A * (B*(‖e.snd‖*‖v‖)) by positivity)
    have eq : prodOp T w v =
        e.left (prodOp R w (e.fst v)) + prodOp T w (e.right (e.snd v)) := by
      rw [← e.restricts,← map_add,e.split]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    unfold loss
    linarith [show 0 ≤ w.length * A * B * ‖v‖ by positivity]
  apply (le_div_iff₀' (pow_pos pg w.length)).mp
  refine (prodOp T w).opNorm_le_bound (by positivity) (fun v => ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact e' v

end Extension

end Passage
end FlagRecovery.Barrier
end

/-! ### ExtensionLogs -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}


variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

theorem unfold_bill (inj : ∀ i, Function.Injective (T i)) (r : ℝ) (w : List I) :
    Real.exp (bill T r w) = (Real.exp r)^w.length * ‖prodOp T w‖ := by
  rw [bill,height,Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr (inj_nonzero (prod_inj inj w))),Real.exp_nat_mul,mul_comm]

variable [Fintype I]

namespace Extension

variable (e : Extension T R Q)

include e in
theorem logs (inj : ∀ i, Function.Injective (T i)) (ri : ∀ i, Function.Injective (R i))
    (qi : ∀ i, Function.Injective (Q i)) (L : ℝ) :
    ∃ D ≥ 0, ∀ r ≤ L, ∀ w : List I, 0 < w.length →
      bill T r w ≤ Real.log w.length + D + edge (bill R r) w + edge (bill Q r) w := by
  let C := Real.exp L * ∑ i, ‖e.off i‖
  have pc : 0 ≤ C := by unfold C; positivity
  have pL := e.loss_ge pc
  refine ⟨Real.log (e.loss C), Real.log_nonneg pL, fun r hr w len => ?_⟩
  have jump (i) : Real.exp r * ‖e.off i‖ ≤ C :=
    mul_le_mul (Real.exp_le_exp.mpr hr)
      (single_le_sum (f := fun j => ‖e.off j‖) (fun _ _ => norm_nonneg _)
        (mem_univ i)) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mp
  rw [unfold_bill inj,Real.exp_add,Real.exp_add,Real.exp_add,
    Real.exp_log (zero_lt_one.trans_le pL),Real.exp_log (by positivity)]
  refine e.walk_est (Real.exp_pos r) pc
    (Real.one_le_exp (edge_nn _ _)) (Real.one_le_exp (edge_nn _ _)) jump w len ?_ ?_
  · intro u v h
    rw [← unfold_bill ri]
    exact Real.exp_le_exp.mpr (edge_back _ ⟨u,h.symm⟩)
  · intro u v h
    rw [← unfold_bill qi]
    exact Real.exp_le_exp.mpr (edge_front _ ⟨v,h.symm⟩)

end Extension

end Passage
end FlagRecovery.Barrier
end

/-! ### ExtensionResponse -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}

variable [Fintype I] {p : Law I}
    [Nontrivial V] [Nontrivial X] [Nontrivial Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]

namespace Extension
variable (e : Extension T R Q)

include e in
theorem response (inj : ∀ i, Function.Injective (T i))
    (left : Responsive p R) (right : Responsive p Q) : Responsive p T := by
  obtain ⟨C,hc,cmp⟩ := e.compare_norms
  have ri := e.inj_left inj
  have qi := e.inj_right inj
  obtain ⟨A,ha,l⟩ := left
  obtain ⟨B,hb,r⟩ := right
  refine ⟨Real.log C+A+B,add_nonneg (add_nonneg (Real.log_nonneg hc) ha) hb,
    fun w len s low => ?_⟩
  have l' := subquotient_log inj ri hc (fun u => (cmp u).1) w
  have r' := subquotient_log inj qi hc (fun u => (cmp u).2) w
  obtain ⟨K,hk,u⟩ := l w len s (by linarith)
  obtain ⟨L,hl,v⟩ := r w len s (by linarith)
  obtain ⟨e'⟩ := e.grouped_extension w.length
  obtain ⟨D,hd,logs⟩ := e'.logs (grouped_inj inj _) (grouped_inj ri _)
    (grouped_inj qi _) |s|
  refine ⟨64 * (256+D^4+4000*K+4000*L), by positivity, fun t ht => ?_⟩
  have mul : t*s ≤ |s| := (mul_le_mul_of_nonneg_left (le_abs_self s) ht.1.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht.2.le)
  exact joined_fourth hd (edge_nn _) (edge_nn _)
    ((u t ht).maximal hk (bill_empty _ _) (bill_sub (grouped_inj ri _) _))
    ((v t ht).maximal hl (bill_empty _ _) (bill_sub (grouped_inj qi _) _))
    (logs _ mul)

end Extension

end Passage
end FlagRecovery.Barrier
end

/-! ### ProductResponse -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module

universe u

variable {I : Type*} [Fintype I] {p : Law I}

/-- Dimension induction over arbitrary invariant extensions. -/
theorem response_dim (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [Nontrivial V] (T : I → V →L[ℝ] V),
      finrank ℝ V < n → (∀ i, Function.Injective (T i)) →
      NoGrowth p T → Responsive p T := by
  induction n with
  | zero => intro V _ _ _ _ T lt; omega
  | succ n ih =>
    intro V _ _ _ _ T h inj slow
    by_cases simple : SimpleAction T
    · exact simple_response inj simple slow
    unfold SimpleAction at simple
    push Not at simple
    obtain ⟨U,sub,nz,proper⟩ := simple
    obtain ⟨W,split⟩ := U.exists_isCompl
    obtain ⟨u,w,du,dw⟩ := split_dims nz proper split
    obtain ⟨R,Q,⟨e⟩⟩ := extension_of_subspace sub split
    obtain ⟨C,hc,cmp⟩ := e.compare_norms
    have ri := e.inj_left inj
    have qi := e.inj_right inj
    have l := slow_factor inj slow (subquotient_log inj ri hc (fun s => (cmp s).1))
    have r := slow_factor inj slow (subquotient_log inj qi hc (fun s => (cmp s).2))
    exact e.response inj (ih U R (by omega) ri l) (ih W Q (by omega) qi r)

theorem response {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {T : I → V →L[ℝ] V}
    (inj : ∀ i, Function.Injective (T i)) (slow : NoGrowth p T) :
    Responsive p T :=
  response_dim (finrank ℝ V+1) V T (by omega) inj slow

end Passage
end FlagRecovery.Barrier
end
