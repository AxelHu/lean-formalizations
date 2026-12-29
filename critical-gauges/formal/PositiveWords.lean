import PassageFoundations
import FiniteGeometry

/-! ### LetterChain -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

/-- A finite alphabet with all letters present. -/
structure Law (I : Type*) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

namespace Law

variable {I S : Type*} [Fintype I] (p : Law I)

/-- Use the same probabilities at every state. -/
def run (f : I → S → S) : Chain S I where
  move s i := f i s
  p _ := p.p
  nonneg _ i := (p.pos i).le
  total _ := p.total

def weight : List I → ℝ
  | [] => 1
  | i :: w => p.p i * weight w

theorem weight_pos (w : List I) : 0 < p.weight w := by
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact mul_pos (p.pos i) ih

/-- Letters in a list are read in chronological order. -/
def follow (f : I → S → S) : List I → S → S
  | [], s => s
  | i :: w, s => follow f w (f i s)

theorem one_path (f : I → S → S) (w : List I) (F : S → ℝ)
    (pos : ∀ s, 0 ≤ F s) (s : S) :
    p.weight w * F (follow f w s) ≤ (p.run f).atTime F w.length s := by
  induction w generalizing s with
  | nil => exact (one_mul _).le
  | cons i w ih =>
    have nn (x : S) : 0 ≤ (p.run f).atTime F w.length x := by
      simpa only [Chain.time_const] using (p.run f).time_mono (f := fun _ => 0) pos w.length x
    rw [weight, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (f i s)) (p.pos i).le).trans ?_
    exact single_le_sum (f := fun j => p.p j * (p.run f).atTime F w.length (f j s))
      (fun j _ => mul_nonneg (p.pos j).le (nn _)) (mem_univ i)

theorem take_out (f : I → S → S) (F : S → ℝ) (n : ℕ) (s : S) :
    (p.run f).atTime F (n+1) s =
      ∑ i, p.p i * (p.run f).atTime F n (f i s) := rfl

theorem transport {X : Type*} (f : I → S → S) (a : I → X → X) (π : S → X)
    (h : ∀ s i, π (f i s) = a i (π s)) (F : X → ℝ) (n : ℕ) (s : S) :
    (p.run f).atTime (F ∘ π) n s = (p.run a).atTime F n (π s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [take_out, ih, h]

end Law

end Passage
end FlagRecovery.Barrier
end

/-! ### ProductAction -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Irreducible

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Products act on the left. The first letter in the list acts first. -/
def prodOp (T : I → V →L[ℝ] V) : List I → V →L[ℝ] V
  | [] => 1
  | i :: w => prodOp T w * T i

theorem snoc (T : I → V →L[ℝ] V) (w : List I) (i : I) :
    prodOp T (w ++ [i]) = T i * prodOp T w := by
  induction w with
  | nil => simp [prodOp]
  | cons j w ih => rw [List.cons_append, prodOp, ih, prodOp, mul_assoc]

theorem app (T : I → V →L[ℝ] V) (w : List I) (x : V) :
    Law.follow (fun i x => T i x) w x = prodOp T w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (T i x)

theorem app_matrix (T : I → V →L[ℝ] V) (w : List I) (B : V →L[ℝ] V) :
    Law.follow (fun i B => T i * B) w B = prodOp T w * B := by
  induction w generalizing B with
  | nil => exact (one_mul B).symm
  | cons i w ih => rw [Law.follow, ih, prodOp, mul_assoc]

/-- Strong irreducibility of the letter action. -/
abbrev StrongAction (T : I → V →L[ℝ] V) :=
  Strong fun i => (T i).toLinearMap

variable [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

theorem escape (hs : StrongAction T) {x : V} (hx : x ≠ 0)
    {F : Set (Submodule ℝ V)} (fin : F.Finite) (proper : ∀ U ∈ F, U ≠ ⊤) :
    ∃ w, prodOp T w x ∉ covered F := by
  let X := Set.range fun w => prodOp T w x
  have inv (i : I) : Set.MapsTo (T i).toLinearMap X X := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w ++ [i], by simp only [snoc]; rfl⟩
  by_contra! bad
  apply hs.escape inv (show x ∈ X from ⟨[],rfl⟩) hx fin proper
  rintro _ ⟨w,rfl⟩
  exact bad w

theorem nonzero_bridge (hs : StrongAction T) {B C : V →L[ℝ] V}
    (hb : B ≠ 0) (hc : C ≠ 0) : ∃ w, C * (prodOp T w * B) ≠ 0 := by
  have h : ∃ x, B x ≠ 0 := by
    by_contra! hz
    exact hb (ContinuousLinearMap.ext hz)
  obtain ⟨x,hx⟩ := h
  have hker : C.ker ≠ ⊤ := fun e => hc (ContinuousLinearMap.ext fun y =>
    DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) y)
  obtain ⟨w,hw⟩ := escape hs hx (Set.finite_singleton C.ker)
    (fun U hu => by rw [show U = C.ker from hu]; exact hker)
  refine ⟨w,fun bad => hw ⟨C.ker,rfl,LinearMap.mem_ker.mpr ?_⟩⟩
  exact DFunLike.congr_fun bad x

end Passage
end FlagRecovery.Barrier
end

/-! ### ProductLaw -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I : Type*} [Fintype I] (p : Law I)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : I → V →L[ℝ] V)

/-- The state is the current product, not its direction. -/
abbrev opChain := p.run (fun i (B : V →L[ℝ] V) => T i * B)

theorem time_sum {S : Type*} (P : Chain S I) {J : Type*} (K : Finset J)
    (F : J → S → ℝ) (n : ℕ) (s : S) :
    P.atTime (fun t => ∑ j ∈ K, F j t) n s = ∑ j ∈ K, P.atTime (F j) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Chain.time_succ,funext ih]
    exact P.step_sum K (fun j => P.atTime (F j) n) s

theorem at_product (F : (V →L[ℝ] V) → ℝ) (n : ℕ) (B C : V →L[ℝ] V) :
    (opChain p T).atTime (fun A => F (A*B)) n C =
      (opChain p T).atTime F n (C*B) := by
  exact p.transport (fun i A => T i * A) (fun i A => T i * A) (fun A => A*B)
    (fun _ _ => mul_assoc _ _ _) F n C

/-- Expose the last n letters first. j letters can then be inserted between
    the starting product B and this tail without changing the product law. -/
theorem splice (F : (V →L[ℝ] V) → ℝ) (n j : ℕ) (B : V →L[ℝ] V) :
    (opChain p T).atTime F (n+j) B =
    (opChain p T).atTime (fun C =>
      (opChain p T).atTime (fun D => F (C*D)) j B) n 1 := by
  induction j generalizing B with
  | zero => exact (at_product p T F n B 1).trans (by rw [one_mul, Nat.add_zero]) |>.symm
  | succ j ih =>
    rw [← Nat.add_assoc, Chain.time_succ, Chain.step]
    have distribute : (fun C => (opChain p T).atTime (fun D => F (C*D)) (j+1) B) =
        fun C => ∑ i, p.p i * (opChain p T).atTime (fun D => F (C*D)) j (T i * B) := rfl
    rw [distribute,time_sum (opChain p T) univ (fun i C =>
      p.p i * (opChain p T).atTime (fun D => F (C*D)) j (T i * B))]
    apply sum_congr rfl
    intro i _
    rw [Chain.time_smul]
    exact congrArg (p.p i * ·) (ih (T i * B))

end Passage
end FlagRecovery.Barrier
end

/-! ### FirstExit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {S I : Type*} [Fintype I] (P : Chain S I)

theorem time_nonneg {F : S → ℝ} (h : ∀ s, 0 ≤ F s) (n : ℕ) (s : S) :
    0 ≤ P.atTime F n s := by
  simpa only [Chain.time_const] using P.time_mono (f := fun _ => 0) h n s

theorem live_nonneg (H : S → ℝ) (n : ℕ) (s : S) : 0 ≤ P.live H n s := by
  induction n generalizing s with
  | zero =>
    simp only [Chain.live]
    split <;> norm_num
  | succ n ih =>
    simp only [Chain.live]
    split
    · exact sum_nonneg fun i _ => mul_nonneg (P.nonneg s i) (ih _)
    · exact le_rfl

/-- A terminal charge paid at every exposed exit may be moved to the root.
    In particular it is imposed only once, not once per possible exit time. -/
theorem pay_once (H K : S → ℝ) (D : ℕ → S → ℝ)
    (positive : ∀ n s, 0 ≤ D n s)
    (harmonic : ∀ n s, D (n+1) s = P.step (D n) s)
    (paid : ∀ n s, 0 < H s → K s ≤ 0 → 1 ≤ D n s)
    (n : ℕ) (s : S) : P.live H n s ≤ P.live K n s + D n s := by
  induction n generalizing s with
  | zero =>
    simp only [Chain.live]
    split
    next h =>
      split
      · exact le_add_of_nonneg_right (positive _ _)
      next k => rw [zero_add]; exact paid _ _ h (le_of_not_gt k)
    next =>
      split <;> linarith [positive 0 s]
  | succ n ih =>
    by_cases h : 0 < H s
    · by_cases k : 0 < K s
      · simp only [Chain.live,if_pos h,if_pos k]
        rw [harmonic, ← Chain.step_add]
        exact P.step_mono (fun _ => ih _)
      exact (P.live_le H _ s).trans ((paid _ _ h (le_of_not_gt k)).trans
        (le_add_of_nonneg_left (live_nonneg _ _ _ _)))
    simp only [Chain.live, if_neg h]
    exact add_nonneg (live_nonneg P K (n+1) s) (positive _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) (T : I → V →L[ℝ] V)

def charge (F : (V →L[ℝ] V) → ℝ) (m n : ℕ) (B : V →L[ℝ] V) :=
  (m:ℝ) * ∑ j ∈ range (m+1), (opChain p T).atTime F (n+j) B

theorem charge_pos {F : (V →L[ℝ] V) → ℝ} (h : ∀ B, 0 ≤ F B)
    (m n : ℕ) (B : V →L[ℝ] V) : 0 ≤ charge p T F m n B :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => time_nonneg _ h _ _)

theorem charge_harmonic (F : (V →L[ℝ] V) → ℝ) (m n : ℕ) (B : V →L[ℝ] V) :
    charge p T F m (n+1) B = (opChain p T).step (charge p T F m n) B := by
  unfold charge
  rw [Chain.step_smul, Chain.step_sum (opChain p T) _ (fun j => (opChain p T).atTime F (n+j))]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show n+1+j = n+j+1 by omega]
  rfl

end Passage
end FlagRecovery.Barrier
end

/-! ### UnitBridge -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

/-- One finite bridge length works simultaneously for every pair of
    normalized operators, with a lower bound on the probability of the
    particular bridge that works. -/
theorem unit_bridge (p : Law I) (hs : StrongAction T) :
    ∃ m : ℕ, 0 < m ∧ ∀ B C : V →L[ℝ] V, ‖B‖ = 1 → ‖C‖ = 1 →
      ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
        ‖prodOp T w‖ < (m:ℝ)*‖C*(prodOp T w*B)‖ := by
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  let K := Metric.sphere (0 : V →L[ℝ] V) 1
  have hc : IsCompact K := isCompact_sphere _ _
  let A := fun q : (V →L[ℝ] V) × (V →L[ℝ] V) => fun n : ℕ =>
    ∃ w : List I, w.length ≤ n ∧ 1 ≤ (n:ℝ)*p.weight w ∧
      ‖prodOp T w‖ < (n:ℝ)*‖q.2*(prodOp T w*q.1)‖
  have mono (q) {a b : ℕ} (hab : a ≤ b) (h : A q a) : A q b := by
    obtain ⟨w,hw,hp,h⟩ := h
    have l : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact ⟨w,hw.trans hab,hp.trans (mul_le_mul_of_nonneg_right l (p.weight_pos w).le),
      h.trans_le (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  have near (q) (hq : q ∈ K ×ˢ K) : ∃ n, ∀ᶠ y in 𝓝 q, A y n := by
    have pos (B : V →L[ℝ] V) (hb : B ∈ K) : B ≠ 0 :=
      norm_pos_iff.mp (by rw [show ‖B‖ = 1 by simpa [K, Metric.mem_sphere] using hb]; exact one_pos)
    obtain ⟨w,hw⟩ := nonzero_bridge hs (pos _ hq.1) (pos _ hq.2)
    obtain ⟨n,hn⟩ := exists_nat_gt (max (w.length:ℝ) (max (1 / p.weight w)
      (‖prodOp T w‖ / ‖q.2*(prodOp T w*q.1)‖)))
    obtain ⟨len,rest⟩ := max_lt_iff.mp hn
    obtain ⟨pr,large⟩ := max_lt_iff.mp rest
    have b := (div_lt_iff₀ (norm_pos_iff.mpr hw)).mp large
    have cont : Continuous (fun y : (V →L[ℝ] V) × (V →L[ℝ] V) =>
        (n:ℝ)*‖y.2*(prodOp T w*y.1)‖) :=
      continuous_const.mul (continuous_snd.mul (continuous_const.mul continuous_fst)).norm
    refine ⟨n,?_⟩
    filter_upwards [(cont.tendsto q).eventually (Ioi_mem_nhds b)] with y hy
    exact ⟨w,by exact_mod_cast len.le,((div_lt_iff₀ (p.weight_pos w)).mp pr).le,hy⟩
  obtain ⟨n,h⟩ := compact_index (hc.prod hc) A mono near
  refine ⟨n+1,Nat.succ_pos n,fun B C hb hc' => mono (B,C) (Nat.le_succ n) (h _ ?_)⟩
  simp [K, hb, hc']

def Bridges (p : Law I) (T : I → V →L[ℝ] V) (m : ℕ) : Prop :=
  0 < m ∧ ∀ B C : V →L[ℝ] V, B ≠ 0 → C ≠ 0 →
    ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
      ‖prodOp T w‖*‖C‖*‖B‖ ≤ (m:ℝ)*‖C*(prodOp T w*B)‖

theorem bridges (p : Law I) (hs : StrongAction T) : ∃ m, Bridges p T m := by
  obtain ⟨m,hm,h⟩ := unit_bridge p hs
  refine ⟨m,hm,fun B C hb hc => ?_⟩
  have xb := norm_pos_iff.mpr hb
  have xc := norm_pos_iff.mpr hc
  obtain ⟨w,len,pr,k⟩ := h (‖B‖⁻¹ • B) (‖C‖⁻¹ • C)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xb),inv_mul_cancel₀ xb.ne'])
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xc),inv_mul_cancel₀ xc.ne'])
  refine ⟨w,len,pr,?_⟩
  rw [mul_smul_comm,smul_mul_assoc,mul_smul_comm,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xc),
    abs_of_pos (inv_pos.mpr xb)] at k
  apply le_of_lt
  calc
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right k xc) xb
    _ = _ := by field_simp

end Passage
end FlagRecovery.Barrier
end

/-! ### SpreadingWords -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : I → V →L[ℝ] V}

open scoped Classical in
/-- A finite family with at most dim U entries in each proper subspace U.
    It may be adapted to its initial vector. -/
theorem general_position (hs : StrongAction T) {x : V} (hx : x ≠ 0) (m : ℕ) :
    ∃ w : Fin m → List I, ∀ U : Submodule ℝ V, U ≠ ⊤ →
      (∑ j, if prodOp T (w j) x ∈ U then 1 else 0 : ℕ) ≤ finrank ℝ U := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    let v (j) := prodOp T (w j) x
    let sp (a : Set (Fin m)) := Submodule.span ℝ (v '' a)
    let F := Set.range sp \ {⊤}
    have fin : F.Finite := (Set.finite_range sp).diff
    obtain ⟨u,hu⟩ := escape hs hx fin (fun _ h => h.2)
    refine ⟨Fin.cons u w,fun U hU => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    split
    next h =>
      let S := {j | v j ∈ U}
      have le : sp S ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact hj
      have small : sp S ≠ ⊤ := fun eq => hU (top_unique (eq ▸ le))
      have lt : sp S < U := by
        exact lt_of_le_not_ge le (fun back => hu ⟨sp S,⟨⟨S,rfl⟩,small⟩,back h⟩)
      have cmp : (∑ j, if v j ∈ U then 1 else 0 : ℕ) ≤
          ∑ j, if v j ∈ sp S then 1 else 0 := by
        apply sum_le_sum
        intro j _
        by_cases hj : v j ∈ U
        · have hj' : v j ∈ sp S := Submodule.subset_span ⟨j,hj,rfl⟩
          simp [hj,hj']
        simp [hj]
      rw [add_comm]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (cmp.trans (hw _ small))
        (Submodule.finrank_lt_finrank_of_lt lt))
    next => rw [zero_add]; exact hw U hU

end Passage
end FlagRecovery.Barrier
end

/-! ### ThickPosition -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def thin (x : V) (a : ℝ) (B : V →L[ℝ] V) : ℝ :=
  if ‖B x‖ ≤ a*‖B‖ then 1 else 0

theorem thin_pos (x : V) (a : ℝ) (B : V →L[ℝ] V) : 0 ≤ thin x a B := by
  unfold thin
  split <;> norm_num

variable [FiniteDimensional ℝ V]

open scoped Classical in
theorem thick_position {m : ℕ} (v : Fin m → V)
    (gen : ∀ U : Submodule ℝ V, U ≠ ⊤ →
      (∑ j, if v j ∈ U then 1 else 0 : ℕ) ≤ finrank ℝ U) :
    ∃ a > 0, ∀ B : V →L[ℝ] V, B ≠ 0 →
        ∑ j, thin (v j) a B ≤ (finrank ℝ V:ℝ) := by
  classical
  let A (B : V →L[ℝ] V) (a : ℝ) :=
    (∑ j, if ‖B (v j)‖ ≤ a then 1 else 0 : ℕ) ≤ finrank ℝ V
  have mono (B) {a b : ℝ} (_ : 0 < a) (h : a ≤ b) (hb : A B b) : A B a := by
    refine le_trans (sum_le_sum fun j _ => ?_) hb
    split
    next h' => rw [if_pos (h'.trans h)]
    next => exact Nat.zero_le _
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  have nearby (B : V →L[ℝ] V) (hB : B ∈ Metric.sphere (0 : V →L[ℝ] V) 1) :
      ∃ r > 0, ∀ᶠ C in 𝓝 B, A C r := by
    have nb : B ≠ 0 := norm_pos_iff.mp (by rw [show ‖B‖ = 1 by simpa using hB]; exact one_pos)
    have hk : B.ker ≠ ⊤ := fun e => nb (ContinuousLinearMap.ext fun y =>
      DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) y)
    have sep (j : Fin m) : ∃ r > 0, ∀ᶠ C : V →L[ℝ] V in 𝓝 B,
        ‖C (v j)‖ ≤ r → v j ∈ B.ker := by
      by_cases h : v j ∈ B.ker
      · exact ⟨1, one_pos, Eventually.of_forall fun _ _ => h⟩
      have l := norm_pos_iff.mpr (show B (v j) ≠ 0 from fun e => h (LinearMap.mem_ker.mpr e))
      have ct : Continuous (fun C : V →L[ℝ] V => ‖C (v j)‖) :=
        (ContinuousLinearMap.apply ℝ V (v j)).continuous.norm
      refine ⟨_,half_pos l,?_⟩
      filter_upwards [(ct.tendsto B).eventually (Ioi_mem_nhds (half_lt_self l))] with C hc
      exact fun e => False.elim (hc.not_ge e)
    choose r hr he using sep
    have sm : ∃ a > 0, ∀ j, a ≤ r j := by
      by_cases h : (univ : Finset (Fin m)).Nonempty
      · exact ⟨univ.inf' h r, (lt_inf'_iff _).mpr (fun j _ => hr j),
          fun j => inf'_le r (mem_univ j)⟩
      exact ⟨1,one_pos,fun j => False.elim (h ⟨j,mem_univ _⟩)⟩
    obtain ⟨a,ha,sm⟩ := sm
    refine ⟨a,ha,?_⟩
    filter_upwards [eventually_all.mpr he] with C hC
    refine le_trans (sum_le_sum fun j _ => ?_) ((gen _ hk).trans B.ker.finrank_le)
    split
    next h => rw [if_pos (hC j (h.trans (sm j)))]
    next => exact Nat.zero_le _
  obtain ⟨a,ha,h⟩ := compact_lower (isCompact_sphere (0 : V →L[ℝ] V) 1) A mono nearby
  refine ⟨a,ha,fun B nb => ?_⟩
  have hb := norm_pos_iff.mpr nb
  have k := h (‖B‖⁻¹ • B) (by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'])
  unfold A at k
  simp only [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_comm ‖B‖] at k
  unfold thin
  exact_mod_cast k

end Passage
end FlagRecovery.Barrier
end

/-! ### BridgePayment -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V} {m : ℕ}

/-- If the operator is still large and the vector has fallen below a smaller
    level, a short insertion guarantees the terminal thinness test. -/
theorem Bridges.thin_word (h : Bridges p T m)
    {a l : ℝ} (ha : 0 < a) (hl : 0 < l) {B : V →L[ℝ] V} {x : V}
    (hb : l < ‖B‖) (small : ‖B x‖ ≤ a*l/(m:ℝ)) (C : V →L[ℝ] V) :
    ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
        thin x a (C*(prodOp T w*B)) = 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.1
  by_cases hc : C = 0
  · refine ⟨[],Nat.zero_le _,?_,?_⟩
    · rw [Law.weight,mul_one]
      exact_mod_cast h.1
    · simp [hc,thin]
  obtain ⟨w,len,pr,align⟩ := h.2 B C (norm_pos_iff.mp (hl.trans hb)) hc
  refine ⟨w,len,pr,if_pos ?_⟩
  calc
    _ ≤ ‖C‖ * ‖prodOp T w (B x)‖ := C.le_opNorm _
    _ ≤ ‖C‖ * (‖prodOp T w‖ * (a*‖B‖/(m:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((prodOp T w).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (small.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.le ha.le) hm.le))
        (norm_nonneg _))
    _ = (a/(m:ℝ)) * (‖prodOp T w‖*‖C‖*‖B‖) := by ring
    _ ≤ (a/(m:ℝ)) * ((m:ℝ) * ‖C * (prodOp T w * B)‖) :=
        mul_le_mul_of_nonneg_left align (by positivity)
    _ = _ := by field_simp

theorem payment {B : V →L[ℝ] V} {F : (V →L[ℝ] V) → ℝ} (pos : ∀ D, 0 ≤ F D)
    (witness : ∀ C : V →L[ℝ] V, ∃ w : List I, w.length ≤ m ∧
      1 ≤ (m:ℝ)*p.weight w ∧ F (C*(prodOp T w*B)) = 1) (n : ℕ) :
    1 ≤ charge p T F m n B := by
  let P := opChain p T
  let R := fun j (C : V →L[ℝ] V) => P.atTime (fun D => F (C*D)) j B
  have paid (C : V →L[ℝ] V) : 1 ≤ (m:ℝ) * ∑ j ∈ range (m+1), R j C := by
    obtain ⟨w,hw,hp,hk⟩ := witness C
    have g := p.one_path (fun i D => T i * D) w (fun D => F (C*D))
      (fun _ => pos _) B
    rw [app_matrix, hk, mul_one] at g
    apply hp.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans g
    exact single_le_sum (f := fun j => R j C)
      (fun _ _ => time_nonneg P (F := fun D => F (C*D)) (fun _ => pos _) _ _)
      (mem_range.mpr (Nat.lt_succ_of_le hw))
  have h := P.time_mono (f := fun _ => 1) paid n 1
  simp only [Chain.time_const, Chain.time_smul, time_sum P (range (m+1)) R] at h
  unfold charge
  simp only [splice p T F n]
  exact h

theorem Bridges.compare (h : Bridges p T m) (x : V)
    {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) (G : V →L[ℝ] V) :
    (opChain p T).live (fun B => ‖B‖ - l) n G ≤
      (opChain p T).live (fun B => ‖B x‖ - a*l/(m:ℝ)) n G +
      charge p T (thin x a) m n G := by
  exact pay_once _ _ _ _ (charge_pos p T (thin_pos _ _) m)
    (charge_harmonic _ _ _ _) (fun k _ hb he => payment (thin_pos x a)
      (h.thin_word ha hl (sub_pos.mp hb) (sub_nonpos.mp he)) k) n G

end Passage
end FlagRecovery.Barrier
end

/-! ### SurvivalChange -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I]

theorem live_mono (P : Chain S I) {H K : S → ℝ}
    (dom : ∀ s, 0 < H s → 0 < K s) (n : ℕ) (s : S) :
    P.live H n s ≤ P.live K n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : 0 < H s
    · simp only [Chain.live,if_pos h,if_pos (dom s h),le_refl]
    exact le_trans (by simp only [Chain.live, if_neg h, le_refl]) (live_nonneg P K 0 s)
  | succ n ih =>
    by_cases h : 0 < H s
    · simp only [Chain.live,if_pos h,if_pos (dom s h)]
      exact P.step_mono (fun _ => ih _)
    exact le_trans (by simp only [Chain.live,if_neg h,le_refl]) (live_nonneg P K (n+1) s)

theorem live_decreases (P : Chain S I) (H : S → ℝ) (n : ℕ) (s : S) :
    P.live H (n+1) s ≤ P.live H n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : 0 < H s
    · exact (P.live_le H _ _).trans_eq (by simp [Chain.live,h])
    simp [Chain.live,h]
  | succ n ih =>
    simp only [Chain.live]
    split
    · exact P.step_mono (fun _ => ih _)
    · exact le_rfl

theorem follow_one (P : Chain S I) {H : S → ℝ} (n : ℕ) (s : S)
    (hs : 0 < H s) (i : I) :
    P.p s i * P.live H n (P.move s i) ≤ P.live H n s := by
  apply le_trans _ (live_decreases P H n s)
  simp only [Chain.live,if_pos hs,Chain.step]
  exact single_le_sum (f := fun j => P.p s j * P.live H n (P.move s j))
    (fun _ _ => mul_nonneg (P.nonneg _ _) (live_nonneg _ _ _ _)) (mem_univ i)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) (T : I → V →L[ℝ] V)

abbrev vectors := p.run (fun i x => T i x)

def lasts (x : V) (l : ℝ) (n : ℕ) :=
  (vectors p T).live (fun y => ‖y‖ - l) n x

theorem lasts_product (x : V) (l : ℝ) (n : ℕ) (B : V →L[ℝ] V) :
    (opChain p T).live (fun A => ‖A x‖ - l) n B = lasts p T (B x) l n := by
  unfold lasts
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    simp only [Chain.live]
    split
    · apply sum_congr rfl
      intro i _
      exact congrArg (p.p i * ·) (ih (T i * B))
    · rfl

theorem lasts_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : V) :
    lasts p T x b n ≤ lasts p T x a n :=
  live_mono _ (fun _ h => by linarith) n x

end Passage
end FlagRecovery.Barrier
end
