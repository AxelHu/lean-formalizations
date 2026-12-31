import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Analysis.SpecificLimits.Basic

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

/-! ### AffineLevels -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : I → V →ₗ[ℝ] V} (h : Strong T)
    {f : V →ₗ[ℝ] ℝ}

include h

omit [FiniteDimensional ℝ V] in
theorem Strong.direction (dim : 1 < Module.finrank ℝ V) (hf : f ≠ 0) :
    ∃ i, f.comp (T i) ≠ f ∧ f.comp (T i) ≠ -f := by
  by_contra hc
  have hm : ∀ i, f.comp (T i) = f ∨ f.comp (T i) = -f := by
    intro i
    by_cases e : f.comp (T i) = f
    · exact Or.inl e
    · exact Or.inr (Classical.byContradiction fun h' => hc ⟨i,e,h'⟩)
  have hk : Function.Injective f := by
    have hF : ∀ U ∈ ({f.ker} : Set (Submodule ℝ V)), U ≠ ⊤ := by
      intro U hU
      rw [show U = f.ker from hU]
      exact fun e => hf (LinearMap.ker_eq_top.mp e)
    have inv (i : I) : Set.MapsTo (T i) (covered {f.ker}) (covered {f.ker}) := by
      rintro x ⟨U,hU,hx⟩
      have e : U = f.ker := hU
      subst U
      refine ⟨f.ker,rfl,LinearMap.mem_ker.mpr ?_⟩
      change (f.comp (T i)) x = 0
      rcases hm i with h₁|h₂
      · rw [h₁]
        exact hx
      · rw [h₂, LinearMap.neg_apply, LinearMap.mem_ker.mp hx, neg_zero]
    intro x y he
    have hs : x-y ∈ f.ker := LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
    exact sub_eq_zero.mp (h _ (Set.finite_singleton _) hF inv (x-y) ⟨f.ker,rfl,hs⟩)
  have le := LinearMap.finrank_le_finrank_of_injective hk
  rw [Module.finrank_self] at le
  exact dim.not_ge le

/-- A nonzero invariant orbit cannot lie on two opposite affine hyperplanes. -/
theorem Strong.no_levels (dim : 1 < Module.finrank ℝ V) (hf : f ≠ 0)
    {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X) {v : V} (hv : v ∈ X) (hn : v ≠ 0)
    {c : ℝ} (level : ∀ x ∈ X, |f x| = c) : False := by
  obtain ⟨i,h₁,h₂⟩ := h.direction dim hf
  let A := f.comp (T i) - f
  let B := f.comp (T i) + f
  have proper : ∀ U ∈ ({A.ker,B.ker} : Set (Submodule ℝ V)), U ≠ ⊤ := by
    intro U hu
    rcases Set.mem_insert_iff.mp hu with rfl|hU
    · exact fun he => h₁ (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he))
    · rw [show U = B.ker from hU]
      exact fun he => h₂ (eq_neg_of_add_eq_zero_left (LinearMap.ker_eq_top.mp he))
  apply h.escape inv hv hn ((Set.finite_singleton _).insert _) proper
  intro x hx
  have e := (level _ (inv i hx)).trans (level x hx).symm
  rcases abs_eq_abs.mp e with ha|hb
  · exact ⟨A.ker,Set.mem_insert _ _,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ha)⟩
  · exact ⟨B.ker,Set.mem_insert_of_mem _ rfl, LinearMap.mem_ker.mpr
      (show f (T i x)+f x = 0 by rw [hb,neg_add_cancel])⟩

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

/-! ### RankOneLimit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

open Filter Topology

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def product (T : I → V →ₗ[ℝ] V) : List I → V →ₗ[ℝ] V
  | [] => LinearMap.id
  | i :: tail => (T i).comp (product T tail)

theorem product_inv {T : I → V →ₗ[ℝ] V} {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    (w : List I) : Set.MapsTo (product T w) X X := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact fun _ hx => inv i (ih hx)

/-- The projective closure contains a map of rank one. A simple dominant
    eigenvalue of one product supplies this via suitably scaled even powers. -/
def RankOneLimit (T : I → V →ₗ[ℝ] V) : Prop :=
  ∃ (w : ℕ → List I) (c : ℕ → ℝ) (f : V →ₗ[ℝ] ℝ) (z : V),
    (∀ n, 0 < c n) ∧ f ≠ 0 ∧ z ≠ 0 ∧
    ∀ x, Tendsto (fun n => c n • product T (w n) x) atTop (𝓝 (f x • z))

variable [FiniteDimensional ℝ V]

theorem Annulus.compact {X : Set V} (h : Annulus X) : IsCompact X := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨_,L,_,b⟩ := h.bounds
  apply (isCompact_closedBall (0:V) L).of_isClosed_subset h.closed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (b x hx).2

theorem actual_limit {X : Set V} (h : Annulus X)
    {T : I → V →ₗ[ℝ] V} (inv : ∀ i, Set.MapsTo (T i) X X)
    (hs : Strong T) (pr : RankOneLimit T) :
    ∃ (f : V →ₗ[ℝ] ℝ) (v : V), f ≠ 0 ∧ v ≠ 0 ∧
        Set.MapsTo (f.smulRight v) X X := by
  obtain ⟨w,c,f,z,hc,hf,hz,lim⟩ := pr
  obtain ⟨u,hu⟩ := h.nonempty
  obtain ⟨x,hx,hx'⟩ := hs.avoid_kernel inv hu (h.nonzero hu) hf
  obtain ⟨y,hy,j,hj,ht⟩ := h.compact.tendsto_subseq
    (x := fun n => product T (w n) x) (fun n => product_inv inv (w n) hx)
  let a := ‖f x • z‖ / ‖y‖
  have ha : 0 < a := div_pos (norm_pos_iff.mpr (smul_ne_zero hx' hz))
    (norm_pos_iff.mpr (h.nonzero hy))
  have scalar : Tendsto (fun n => c (j n)) atTop (𝓝 a) := by
    have hr := ((lim x).comp hj.tendsto_atTop).norm.div ht.norm (norm_ne_zero_iff.mpr (h.nonzero hy))
    apply hr.congr'
    filter_upwards with n
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hc _)]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr
      (h.nonzero (product_inv inv _ hx)))
  refine ⟨f,a⁻¹ • z,hf,smul_ne_zero (inv_ne_zero ha.ne') hz,?_⟩
  intro t ht
  have hlim := (scalar.inv₀ ha.ne').smul ((lim t).comp hj.tendsto_atTop)
  rw [smul_comm a⁻¹ (f t) z] at hlim
  apply h.closed.mem_of_tendsto hlim
  filter_upwards with n
  simp only [Function.comp_apply, inv_smul_smul₀ (hc _).ne']
  exact product_inv inv _ ht

end Irreducible
end FlagRecovery.Barrier
end

/-! ### NoAnnulus -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V] {T : I → V →ₗ[ℝ] V}

/-- A strongly irreducible action with a rank-one limit cannot preserve a
    nonempty closed set bounded above and away from zero. -/
theorem no_annulus (dim : 1 < Module.finrank ℝ V) (hs : Strong T)
    (pr : RankOneLimit T) {X : Set V} (h : Annulus X)
    (inv : ∀ i, Set.MapsTo (T i) X X) : False := by
  obtain ⟨f,z,hf,hz,hR⟩ := actual_limit h inv hs pr
  let Y := {v | ∃ B : V →ₗ[ℝ] V, Set.MapsTo B X X ∧ v = B z}
  have start : z ∈ Y := ⟨LinearMap.id, fun _ hx => hx,rfl⟩
  have stable (i : I) : Set.MapsTo (T i) Y Y := by
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨(T i).comp B, fun _ hx => inv i (hB hx),rfl⟩
  refine hs.no_levels dim hf stable start hz (c := 1) ?_
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨x,hx⟩ := h.nonempty
  have hRB : Set.MapsTo ((f.smulRight z).comp B) X X := fun _ ht => hR (hB ht)
  apply h.unit hRB (hR hx)
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, smul_smul]
  rw [mul_comm]

end Irreducible
end FlagRecovery.Barrier
end
