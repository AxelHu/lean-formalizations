import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Normed.Module.HahnBanach
import PassageFoundations
import Mathlib.Algebra.Order.Floor.Ring

/-! ### FiniteArrangement -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

/-- A vector lies in a finite arrangement if it belongs to one member. -/
def covered (F : Set (Submodule ℝ V)) : Set V := {v | ∃ W ∈ F, v ∈ W}

def Strong (T : I → V →ₗ[ℝ] V) : Prop :=
  ∀ F : Set (Submodule ℝ V), F.Finite → (∀ W ∈ F, W ≠ ⊤) →
    (∀ i, Set.MapsTo (T i) (covered F) (covered F)) →
    ∀ v ∈ covered F, v = 0

/-- The intersection of all finite unions of subspaces that contain X. -/
def hull (X : Set V) : Set V :=
  {v | ∀ F : Set (Submodule ℝ V), F.Finite → X ⊆ covered F → v ∈ covered F}

theorem subset_hull (X : Set V) : X ⊆ hull X := by
  intro v hv F _ h
  exact h hv

theorem maps_hull {X : Set V} {B : V →ₗ[ℝ] V} (hb : Set.MapsTo B X X) :
    Set.MapsTo B (hull X) (hull X) := by
  intro v hv F fin hf
  have H : X ⊆ covered ((fun W => Submodule.comap B W) '' F) := by
    intro x hx
    obtain ⟨W,hW,hx'⟩ := hf (hb hx)
    exact ⟨W.comap B, ⟨W,hW,rfl⟩, hx'⟩
  obtain ⟨W,⟨U,hU,rfl⟩,hmem⟩ := hv _ (fin.image _) H
  exact ⟨U,hU,hmem⟩

variable [FiniteDimensional ℝ V]

/-- Split a subspace whenever a finite cover separates one of its vectors from X.
    Each new subspace has smaller dimension. -/
theorem decompose (X : Set V) (W : Submodule ℝ V) :
    ∃ F : Set (Submodule ℝ V), F.Finite ∧ X ∩ (W : Set V) ⊆ covered F ∧
      covered F ⊆ hull X := by
  classical
  suffices h : ∀ n : ℕ, ∀ U : Submodule ℝ V, Module.finrank ℝ U < n →
      ∃ F : Set (Submodule ℝ V), F.Finite ∧ X ∩ (U : Set V) ⊆ covered F ∧
        covered F ⊆ hull X from h _ W (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ hn => False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro U hn
    by_cases all : (U : Set V) ⊆ hull X
    · refine ⟨{U}, Set.finite_singleton U, ?_, ?_⟩
      · exact fun v h => ⟨U, rfl, h.2⟩
      · rintro v ⟨Y,hY,hv⟩
        have e : Y = U := hY
        subst Y
        exact all hv
    obtain ⟨x,hx,hbad⟩ := Set.not_subset.mp all
    change ¬ ∀ F : Set (Submodule ℝ V), F.Finite → X ⊆ covered F → x ∈ covered F at hbad
    push Not at hbad
    obtain ⟨F,hf,hX,hmiss⟩ := hbad
    have lower (W : F) : Module.finrank ℝ ↥(U ⊓ W.val) < n := by
      have lt : U ⊓ W.val < U := by
        refine lt_of_le_not_ge inf_le_left (fun le => ?_)
        exact hmiss ⟨W.val,W.property,(le hx).2⟩
      exact (Submodule.finrank_lt_finrank_of_lt lt).trans_le (Nat.le_of_lt_succ hn)
    choose G hG hsub hgood using fun W : F => ih _ (lower W)
    letI : Finite F := hf
    refine ⟨⋃ W : F, G W, Set.finite_iUnion hG, ?_, ?_⟩
    · rintro v ⟨hv,hU⟩
      obtain ⟨Y,hY,hy⟩ := hX hv
      obtain ⟨Z,hZ,hz⟩ := hsub ⟨Y,hY⟩ ⟨hv,hU,hy⟩
      exact ⟨Z,Set.mem_iUnion.mpr ⟨⟨Y,hY⟩,hZ⟩,hz⟩
    · rintro v ⟨Y,hY,hy⟩
      obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hY
      exact hgood W ⟨Y,hw,hy⟩

end Irreducible
end FlagRecovery.Barrier
end

/-! ### OrbitAvoidance -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : I → V →ₗ[ℝ] V}

/-- A nonzero invariant set cannot be trapped in any finite union of proper
    subspaces, even if that particular union is not invariant. -/
theorem Strong.escape (h : Strong T) {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    {v : V} (hv : v ∈ X) (hn : v ≠ 0) {F : Set (Submodule ℝ V)}
    (fin : F.Finite) (small : ∀ U ∈ F, U ≠ ⊤) : ¬ X ⊆ covered F := by
  intro cover
  obtain ⟨G,fg,sub,hg⟩ := decompose X ⊤
  let R := (fun u : Submodule ℝ V × Submodule ℝ V => u.1 ⊓ u.2) '' (G ×ˢ F)
  have fr : R.Finite := (fg.prod fin).image _
  have gap : X ⊆ covered R := by
    intro w hw
    obtain ⟨A,hA,ha⟩ := sub ⟨hw,Submodule.mem_top⟩
    obtain ⟨B,hB,hb⟩ := cover hw
    exact ⟨A ⊓ B,⟨(A,B),⟨hA,hB⟩,rfl⟩,ha,hb⟩
  have inside : covered R ⊆ hull X := by
    rintro w ⟨_,⟨⟨A,B⟩,⟨hA,_⟩,rfl⟩,hw⟩
    exact hg ⟨A,hA,hw.1⟩
  have proper : ∀ U ∈ R, U ≠ ⊤ := by
    rintro _ ⟨⟨A,B⟩,⟨_,hB⟩,rfl⟩ e
    apply small B hB
    apply top_unique
    change A ⊓ B = ⊤ at e
    rw [← e]
    exact inf_le_right
  have maps (i : I) : Set.MapsTo (T i) (covered R) (covered R) := by
    intro t ht
    exact maps_hull (inv i) (inside ht) _ fr gap
  exact hn (h R fr proper maps _ (gap hv))

theorem Strong.avoid_kernel (h : Strong T) {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    {v : V} (hv : v ∈ X) (hn : v ≠ 0) {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ x ∈ X, f x ≠ 0 := by
  by_contra! hc
  apply h.escape inv hv hn (Set.finite_singleton f.ker)
  · rintro U hU
    rw [show U = f.ker from hU]
    exact fun he => hf (LinearMap.ker_eq_top.mp he)
  · exact fun x hx => ⟨f.ker,rfl,LinearMap.mem_ker.mpr (hc x hx)⟩

end Irreducible
end FlagRecovery.Barrier
end

/-! ### Annulus -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Annulus (X : Set V) : Prop where
  nonempty : X.Nonempty
  closed : IsClosed X
  bounds : ∃ l L : ℝ, 0 < l ∧ ∀ x ∈ X, l ≤ ‖x‖ ∧ ‖x‖ ≤ L

namespace Annulus

variable {X : Set V} (h : Annulus X)

include h

omit [NormedSpace ℝ V] in
theorem nonzero {x : V} (hx : x ∈ X) : x ≠ 0 := by
  obtain ⟨l,_,hl,b⟩ := h.bounds
  exact norm_pos_iff.mp (hl.trans_le (b _ hx).1)

/-- An eigenvector in the annulus can only have unimodular eigenvalue. -/
theorem unit {B : V →ₗ[ℝ] V} (hb : Set.MapsTo B X X) {y : V} (hy : y ∈ X)
    {c : ℝ} (hc : B y = c • y) : |c| = 1 := by
  obtain ⟨l,L,hl,b⟩ := h.bounds
  have hpos := hl.trans_le (b y hy).1
  have pow (n : ℕ) : (c^n) • y ∈ X := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have a := hb ih
      rwa [map_smul, hc, smul_smul, ← pow_succ] at a
  have bounds (n : ℕ) : l ≤ |c|^n * ‖y‖ ∧ |c|^n * ‖y‖ ≤ L := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_pow] using b _ (pow n)
  rcases lt_trichotomy |c| 1 with lt|eq|gt
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hl hpos) lt
    exact False.elim ((bounds n).1.not_gt ((lt_div_iff₀ hpos).mp hn))
  · exact eq
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L / ‖y‖) gt
    exact False.elim ((bounds n).2.not_gt ((div_lt_iff₀ hpos).mp hn))

end Annulus

end Irreducible
end FlagRecovery.Barrier
end

/-! ### CompactUniform -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

/-- A common positive lower bound with witnesses allowed to depend on a point. -/
theorem compact_lower {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (A : X → ℝ → Prop)
    (mono : ∀ x {a b}, 0 < a → a ≤ b → A x b → A x a)
    (nearby : ∀ x ∈ K, ∃ r > 0, ∀ᶠ y in 𝓝 x, A y r) :
    ∃ r > 0, ∀ x ∈ K, A x r := by
  refine hc.induction_on (p := fun S => ∃ r > 0, ∀ x ∈ S, A x r)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨r,hr,h⟩
    exact ⟨r,hr,fun x hx => h x (sub hx)⟩
  · rintro s t ⟨r,hr,h⟩ ⟨v,hv,h'⟩
    have hpos := lt_min hr hv
    refine ⟨min r v,hpos,?_⟩
    rintro x (hx|hx)
    · exact mono x hpos (min_le_left _ _) (h x hx)
    · exact mono x hpos (min_le_right _ _) (h' x hx)
  · intro x hx
    obtain ⟨a,ha,hu⟩ := nearby x hx
    exact ⟨{y | A y a},mem_nhdsWithin_of_mem_nhds hu,a,ha,fun _ h => h⟩

theorem compact_index {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (A : X → ℕ → Prop)
    (mono : ∀ x {a b}, a ≤ b → A x a → A x b)
    (nearby : ∀ x ∈ K, ∃ n, ∀ᶠ y in 𝓝 x, A y n) :
    ∃ n, ∀ x ∈ K, A x n := by
  refine hc.induction_on (p := fun S => ∃ n, ∀ x ∈ S, A x n)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨n,h⟩
    exact ⟨n,fun x hx => h x (sub hx)⟩
  · rintro s t ⟨m,h⟩ ⟨n,h'⟩
    refine ⟨max m n,?_⟩
    rintro x (hx|hx)
    · exact mono x (le_max_left _ _) (h x hx)
    · exact mono x (le_max_right _ _) (h' x hx)
  · intro x hx
    obtain ⟨m,hu⟩ := nearby x hx
    exact ⟨{y | A y m},mem_nhdsWithin_of_mem_nhds hu,m,fun _ h => h⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### FiniteCost -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Metric
open scoped ENNReal

variable {E : Type*} [MetricSpace E]

/-- A finite cover of total r-cost at most M. The budget will also force
    its mesh to zero, without any hypothesis on the largest singular value. -/
def Cost (r : ℕ) (X : Set E) (M : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (t : J → Set E), X ⊆ ⋃ j, t j ∧
    ∑ j, (ediam (t j))^r ≤ ENNReal.ofReal M

namespace Cost

variable {r : ℕ} {X Y : Set E} {M N : ℝ}

theorem empty (r : ℕ) (M : ℝ) : Cost r (∅ : Set E) M :=
  ⟨Empty,inferInstance,Empty.elim,Set.empty_subset _,by simp⟩

theorem mono (h : Cost r X M) (le : M ≤ N) : Cost r X N := by
  obtain ⟨J,inst,t,sub,b⟩ := h
  exact ⟨J,inst,t,sub,b.trans (ENNReal.ofReal_le_ofReal le)⟩

theorem union (h : Cost r X M) (g : Cost r Y N) (hm : 0 ≤ M) (hn : 0 ≤ N) :
    Cost r (X ∪ Y) (M+N) := by
  obtain ⟨J,instJ,t,sub,b⟩ := h
  obtain ⟨K,instK,u,sub',b'⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim t u,?_,?_⟩
  · rintro x (hx|hy)
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (sub hx)
      exact Set.mem_iUnion.mpr ⟨Sum.inl j,hj⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (sub' hy)
    exact Set.mem_iUnion.mpr ⟨Sum.inr k,hk⟩
  rw [Fintype.sum_sum_type, ENNReal.ofReal_add hm hn]
  exact add_le_add b b'

theorem finite_union {I : Type*} (s : Finset I) (A : I → Set E) (c : I → ℝ)
    (pos : ∀ i, 0 ≤ c i) (h : ∀ i, Cost r (A i) (c i)) :
    Cost r (⋃ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (E := E) r 0)
  | @insert i s hi ih =>
    rw [sum_insert hi,Finset.set_biUnion_insert]
    exact (h i).union ih (pos i) (sum_nonneg fun j _ => pos _)

theorem all {I : Type*} [Fintype I] (A : I → Set E) (c : I → ℝ)
    (pos : ∀ i, 0 ≤ c i) (h : ∀ i, Cost r (A i) (c i)) :
    Cost r (⋃ i, A i) (∑ i, c i) := by
  simpa using finite_union univ A c pos h

end Cost
end Passage
end FlagRecovery.Barrier
end

/-! ### FormAction -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  E [⋀^Fin r]→L[ℝ] ℝ

theorem form_finite [FiniteDimensional ℝ E] (r : ℕ) :
    FiniteDimensional ℝ (Form E r) := by
  induction r with
  | zero =>
    let e := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
    exact FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  | succ r ih =>
    let f : Form E (r+1) →ₗᵢ[ℝ] E →L[ℝ] Form E r := curryLeftLI
    exact FiniteDimensional.of_injective f.toLinearMap f.injective

/-- Pullback on real alternating forms, in the same order as chronological
    reading of the letters when the affine images nest from the outside. -/
def pull (r : ℕ) (D : E →L[ℝ] E) : Form E r →L[ℝ] Form E r :=
  compContinuousLinearMapCLM D

theorem pull_apply (r : ℕ) (D : E →L[ℝ] E) (ω : Form E r) (v : Fin r → E) :
    pull r D ω v = ω (D ∘ v) := rfl

theorem pull_one (r : ℕ) : pull r (1 : E →L[ℝ] E) = 1 := by
  ext ω v
  rfl

theorem pull_mul (r : ℕ) (D A : E →L[ℝ] E) :
    pull r (D*A) = pull r A * pull r D := by
  ext ω v
  rfl

theorem pull_injective (r : ℕ) {D : E →L[ℝ] E} (onto : Function.Surjective D) :
    Function.Injective (pull r D) := by
  intro ω η he
  ext v
  choose x hx using fun j => onto (v j)
  have h := DFunLike.congr_fun he x
  rw [pull_apply, pull_apply, show D ∘ x = v from funext hx] at h
  exact h

/-- A bound on all r-dimensional volumes generated by vectors in X. -/
def Cap (r : ℕ) (X : Set E) (M : ℝ) : Prop :=
  ∀ (ω : Form E r) (v : Fin r → E), (∀ j, v j ∈ X) → ‖ω v‖ ≤ M*‖ω‖

theorem cap_image (r : ℕ) (D : E →L[ℝ] E) {X : Set E} {R M : ℝ}
    (rad : ∀ x ∈ X, ‖x‖ ≤ R) (hr : 0 ≤ R) (vol : ‖pull r D‖ * R^r ≤ M) :
    Cap r (D '' X) M := by
  intro ω v hv
  choose x hx he using hv
  rw [← show D ∘ x = v from funext he, ← pull_apply]
  have b := (pull r D ω).le_opNorm_mul_prod_of_le (m := x)
    (b := fun _ => R) (fun j => rad _ (hx j))
  simp only [prod_const,card_univ,Fintype.card_fin] at b
  exact b.trans ((mul_le_mul_of_nonneg_right ((pull r D).le_opNorm ω)
    (pow_nonneg hr _)).trans ((mul_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_right vol (norm_nonneg _))))

theorem cap_zero {X : Set E} {M : ℝ} (h : Cap 0 X M) : 1 ≤ M := by
  let e := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  have b := h (e 1) Fin.elim0 (fun j => Fin.elim0 j)
  rw [e.norm_map,norm_one,mul_one] at b
  change ‖(1:ℝ)‖ ≤ M at b
  simpa using b

end Passage
end FlagRecovery.Barrier
end

/-! ### VolumeInduction -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

def liftForm (f : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ω : Form E r) : Form E (r+1) :=
  alternatizeUncurryFin (f.smulRight (pull r P ω))

theorem lift_eval (f : E →L[ℝ] ℝ) {P : E →L[ℝ] E} (ω : Form E r)
    {x : E} (hx : P x = 0) (v : Fin r → E) :
    liftForm f P ω (Fin.cons x v) = f x * ω (P ∘ v) := by
  rw [liftForm,alternatizeUncurryFin_apply, sum_eq_single 0]
  · simp only [Fin.removeNth_zero,Fin.tail_cons,Fin.cons_zero,Fin.val_zero,pow_zero,
      one_smul,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,pull_apply]
  · intro j _ hj
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq_iff.mpr (Ne.symm hj)
    have z : pull r P ω (j.removeNth (α := fun _ => E) (Fin.cons x v)) = 0 := by
      rw [pull_apply]
      apply ω.map_coord_zero k
      simp only [Function.comp_apply,Fin.removeNth_apply,hk,Fin.cons_zero,hx]
    rw [ContinuousLinearMap.smulRight_apply,smul_apply,z,smul_zero,smul_zero]
  · exact fun bad => False.elim (bad (mem_univ _))

def loss (r : ℕ) : ℝ := ((r:ℝ)+1)*2^r

theorem loss_pos (r : ℕ) : 0 < loss r := by unfold loss; positivity

theorem lift_bound {f : E →L[ℝ] ℝ} {P : E →L[ℝ] E} (ω : Form E r)
    (hf : ‖f‖ = 1) (hp : ‖P‖ ≤ 2) : ‖liftForm f P ω‖ ≤ loss r * ‖ω‖ := by
  refine (norm_alternatizeUncurryFin_le _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, hf,one_mul]
  have h : ‖pull r P ω‖ ≤ ‖ω‖ * 2^r := by
    refine (norm_compContinuousLinearMap_le ω P).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp r) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (r:ℝ) + 1 by positivity)).trans_eq
  unfold loss
  ring

theorem cap_project {X : Set E} {M : ℝ} (h : Cap (r+1) X M) (hm : 0 < M)
    {f : E →L[ℝ] ℝ} {P : E →L[ℝ] E} {x : E}
    (hx : x ∈ X) (hn : x ≠ 0) (hf : ‖f‖ = 1) (hx' : f x = ‖x‖)
    (hp : ‖P‖ ≤ 2) (hpx : P x = 0) :
    Cap r (P '' X) (M * loss r / ‖x‖) := by
  intro ω v hv
  choose y hy he using hv
  have b := h (liftForm f P ω) (Fin.cons x y) (by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hx
    · simpa only [Fin.cons_succ] using hy k)
  rw [lift_eval f ω hpx,show P ∘ y = v from funext he,hx',norm_mul,Real.norm_of_nonneg
    (norm_nonneg _)] at b
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hn),mul_comm _ ‖x‖,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (lift_bound _ hf hp) hm.le)

end Passage
end FlagRecovery.Barrier
end

/-! ### LongitudinalNet -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

/-- A simple grid along one real interval. -/
theorem grid {h R : ℝ} (pos : 0 < h) (small : h ≤ R) :
    ∃ (N : ℕ) (c : Fin N → ℝ), 0 < N ∧ (N:ℝ)*h ≤ 3*R ∧
      ∀ t : ℝ, ‖t‖ ≤ R → ∃ j, ‖t - c j‖ ≤ h := by
  let k := ⌊2*R/h⌋₊
  have hr := pos.trans_le small
  have cap : (k:ℝ)*h ≤ 2*R :=
    (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  refine ⟨k+1,fun j => (j.val:ℝ)*h-R,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith
  intro t ht
  rw [Real.norm_eq_abs,abs_le] at ht
  let j := ⌊(t+R)/h⌋₊
  have le : j ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) pos.le)
  have low : (j:ℝ)*h ≤ t+R :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (by linarith) pos.le))
  have high : t+R < ((j:ℝ)+1)*h :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨⟨j,Nat.lt_succ_of_le le⟩,?_⟩
  change ‖t - ((j:ℝ)*h-R)‖ ≤ h
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E]

/-- A cover by finitely many balls of one radius and controlled r-cost. -/
def Net (r : ℕ) (X : Set E) (M : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → E) (h : ℝ), 0 < h ∧ 0 < Fintype.card J ∧
    (∀ x ∈ X, ∃ j, ‖x-c j‖ ≤ h) ∧ (Fintype.card J:ℝ) * h^r ≤ M

theorem net_one {r : ℕ} {X : Set E} {h M : ℝ} (pos : 0 < h)
    (near : ∀ x ∈ X, ‖x‖ ≤ h) (cost : h^r ≤ M) : Net r X M := by
  refine ⟨Unit,inferInstance,fun _ => 0,h,pos,by simp,fun x hx => ⟨(),?_⟩,?_⟩
  · simpa using near x hx
  simpa using cost

theorem net_zero {r : ℕ} (pos : 0 < r) {X : Set E} {M : ℝ}
    (hm : 0 < M) (hx : ∀ x ∈ X, x = 0) : Net r X M := by
  have ph : 0 < min M 1 := lt_min hm one_pos
  apply net_one ph
  · intro x h
    rw [hx x h,norm_zero]
    exact ph.le
  have k := pow_le_of_le_one ph.le (min_le_right M 1) pos.ne'
  exact k.trans (min_le_left M 1)

end Passage
end FlagRecovery.Barrier
end

/-! ### RankDrop -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Split off a longest vector, using a norming functional. The transverse
    operator need not be orthogonal. The norm bound two works in every norm. -/
theorem split_vector {x : E} (hx : x ≠ 0) :
    ∃ (u : E) (f : E →L[ℝ] ℝ) (P : E →L[ℝ] E),
      ‖u‖ = 1 ∧ ‖f‖ = 1 ∧ f x = ‖x‖ ∧ P x = 0 ∧ ‖P‖ ≤ 2 ∧
      ∀ y : E, y = P y + f y • u := by
  obtain ⟨f,hf,h⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  change f x = ‖x‖ at h
  let u := ‖x‖⁻¹ • x
  let P := (1 : E →L[ℝ] E) - f.smulRight u
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨u,f,P,hu,hf,h,?_,?_,?_⟩
  · simp only [P,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smulRight_apply,h,u,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx),sub_self]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => ?_)
    have k := f.le_opNorm z
    rw [hf,one_mul] at k
    have e : ‖P z‖ ≤ ‖z‖ + ‖f z • u‖ := norm_sub_le _ _
    rw [norm_smul,hu,mul_one] at e
    linarith
  · intro y
    exact (sub_add_cancel _ _).symm

end Passage
end FlagRecovery.Barrier
end

/-! ### TubeCover -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

/-- Intervals along the removed coordinate times a transverse ball cover. -/
theorem tube {X : Set E} {R M : ℝ} (hr : 0 < R)
    (rad : ∀ x ∈ X, ‖x‖ ≤ R)
    {u : E} {f : E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hu : ‖u‖ = 1) (hf : ‖f‖ = 1) (split : ∀ x : E, x = P x + f x • u)
    (cover : Net r (P '' X) M) :
    Net (r+1) X ((3 * 2^(r+1)) * R * M) := by
  obtain ⟨J,inst,c,h,hh,card,cov,cost⟩ := cover
  by_cases small : h ≤ R
  · obtain ⟨N,a,hn,price,near⟩ := grid hh small
    let centre (z : J × Fin N) := c z.1 + (a z.2) • u
    refine ⟨J × Fin N,inferInstance,centre,2*h,by positivity,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_pos card hn
    · intro y hy
      obtain ⟨j,hj⟩ := cov _ (Set.mem_image_of_mem P hy)
      have lt : ‖f y‖ ≤ R := (f.le_opNorm _).trans (by rw [hf,one_mul]; exact rad y hy)
      obtain ⟨i,hi⟩ := near _ lt
      refine ⟨(j,i),?_⟩
      have eq : y - centre (j,i) = (P y - c j) + (f y - a i) • u := by
        unfold centre
        nth_rw 1 [split y]
        rw [sub_smul]
        abel
      rw [eq]
      exact le_trans (norm_add_le _ _) (by rw [norm_smul,hu,mul_one]; linarith)
    · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      calc
        _ = 2^(r+1) * ((N:ℝ)*h) * ((Fintype.card J:ℝ)*h^r) := by
          rw [mul_pow,pow_succ h]
          ring
        _ ≤ 2^(r+1) * (3*R) * M := mul_le_mul
          (mul_le_mul_of_nonneg_left price (by positivity)) cost (by positivity) (by positivity)
        _ = _ := by ring
  · apply net_one hr rad
    have le : R^r ≤ M :=
      (pow_le_pow_left₀ hr.le (le_of_not_ge small) r).trans
        ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast card)).trans cost)
    have k : (1:ℝ) ≤ 3*2^(r+1) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left le hr.le).trans
      (le_mul_of_one_le_left (mul_nonneg hr.le ((by positivity : (0:ℝ) ≤ R^r).trans le)) k)

end Passage
end FlagRecovery.Barrier
end

/-! ### CoverByForms -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def factor : ℕ → ℝ
  | 0 => 1
  | r+1 => (3*2^(r+1)) * factor r * loss r

theorem factor_pos (r : ℕ) : 0 < factor r := by
  induction r with
  | zero => exact one_pos
  | succ r ih => rw [factor]; exact mul_pos (by positivity) (loss_pos _)

/-- The size of r-volumes controls the total r-cost of a ball cover.
    The dimension of the ambient space plays no role in the constant. -/
theorem cover_by_forms (r : ℕ) {X : Set E} (comp : IsCompact X) (ne : X.Nonempty)
    {M : ℝ} (hm : 0 < M) (h : Cap r X M) : Net r X (factor r * M) := by
  induction r generalizing X M with
  | zero =>
    obtain ⟨x,_,hx⟩ := comp.exists_isMaxOn ne continuous_norm.continuousOn
    refine net_one (h := ‖x‖+1) (by positivity) (fun y hy =>
      (show ‖y‖ ≤ ‖x‖ from hx hy).trans (le_add_of_nonneg_right one_pos.le)) ?_
    simpa only [factor,pow_zero,one_mul] using cap_zero h
  | succ r ih =>
    obtain ⟨x,hx,maximal⟩ := comp.exists_isMaxOn ne continuous_norm.continuousOn
    have rad (y) (hy : y ∈ X) : ‖y‖ ≤ ‖x‖ := maximal hy
    by_cases hz : x = 0
    · exact net_zero (Nat.succ_pos r) (mul_pos (factor_pos _) hm)
        (fun y hy => norm_le_zero_iff.mp (by simpa only [hz,norm_zero] using rad y hy))
    have hr := norm_pos_iff.mpr hz
    obtain ⟨u,f,P,hu,hf,hfx,hpx,hp,parts⟩ := split_vector hz
    have vol := cap_project h hm hx hz hf hfx hp hpx
    have next := ih (comp.image P.continuous) (ne.image P)
      (div_pos (mul_pos hm (loss_pos _)) hr) vol
    have cov := tube hr rad hu hf parts next
    convert cov using 1
    rw [factor]
    field_simp

end Passage
end FlagRecovery.Barrier
end

/-! ### AffineContent -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] {X : Set E} {r : ℕ} {M : ℝ}

theorem Net.translated (h : Net r X M) (b : E) :
    Cost r ((fun x => x+b) '' X) (2^r*M) := by
  obtain ⟨J,inst,c,t,ht,_,cov,price⟩ := h
  refine ⟨J,inst,fun j => closedBall (c j+b) t,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := cov x hx
    exact Set.mem_iUnion.mpr ⟨j,by rw [mem_closedBall,dist_add_right,dist_eq_norm]; exact hj⟩
  have diam (j : J) : ediam (closedBall (c j+b) t) ≤ ENNReal.ofReal (2*t) := by
    apply ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [mem_closedBall] at hx hy
    linarith [dist_triangle_right x y (c j + b)]
  refine (sum_le_sum (s := univ) (fun j _ => ENNReal.pow_le_pow_left (n := r) (diam j))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left price (by positivity)

variable [NormedSpace ℝ E]

/-- A direct estimate on the r-cost of the affine image of a compact set.
    No choice of singular vectors, Euclidean inner product or dimension
    bound on the ambient space enters the estimate. -/
theorem image_cost (D : E →L[ℝ] E) (b : E) {R : ℝ}
    (comp : IsCompact X) (ne : X.Nonempty) (rad : ∀ x ∈ X, ‖x‖ ≤ R)
    (hr : 0 ≤ R) (hm : 0 < M) (vol : ‖pull r D‖*R^r ≤ M) :
    Cost r ((fun x => D x+b) '' X) (2^r*(factor r*M)) := by
  rw [← Set.image_image (fun x => x+b) D]
  exact (cover_by_forms r (comp.image D.continuous) (ne.image D) hm
    (cap_image r D rad hr vol)).translated b

end Passage
end FlagRecovery.Barrier
end
