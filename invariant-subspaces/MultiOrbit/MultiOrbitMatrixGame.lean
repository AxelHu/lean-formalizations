module
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex
public import MultiOrbit.MultiOrbitMinimaxCompact

@[expose] public section

open scoped BigOperators
namespace DotExplore.MultiOrbit

def gameSimplex (I : Type*) [Fintype I] : Set (I→ℝ) := {p | (∀ i,0≤p i) ∧ ∑ i,p i=1}

theorem gameSimplex_convex (I : Type*) [Fintype I] : Convex ℝ (gameSimplex I) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i=>?_,?_⟩
  · change 0≤a*p i+b*q i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · change ∑ i,(a*p i+b*q i)=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hp.2,hq.2,mul_one,mul_one,hab]

theorem gameSimplex_compact (I : Type*) [Fintype I] : IsCompact (gameSimplex I) := by
  classical
  have hc : IsClosed (gameSimplex I) := by
    have he : gameSimplex I=(⋂ i,{p : I→ℝ | 0≤p i})∩{p | ∑ i,p i=1} := by
      ext p
      simp [gameSimplex]
    rw [he]
    exact (isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hb : gameSimplex I⊆ Set.Icc (0 : I→ℝ) 1 := by
    intro p hp
    refine ⟨hp.1,fun i=>?_⟩
    have hh:=Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>hp.1 j) (Finset.mem_univ i)
    rw [hp.2] at hh
    exact hh
  exact isCompact_Icc.of_isClosed_subset hc hb

theorem gameSimplex_single {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Pi.single i (1:ℝ)∈gameSimplex I := by
  constructor
  · intro j
    simp [Pi.single_apply]
    split <;> norm_num
  · simp

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- A finite real matrix game, with column player minimizing. -/
theorem finite_matrix_game (M : I→J→ℝ) :
    ∃ (p : I→ℝ) (q : J→ℝ) (α : ℝ),
      (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      (∀ j,α≤∑ i,p i*M i j) ∧ (∀ i,∑ j,q j*M i j≤α) := by
  classical
  let X:=gameSimplex J
  let Y:=gameSimplex I
  let f (q : J→ℝ) (p : I→ℝ) := ∑ i,∑ j,p i*q j*M i j
  let Lq (p : I→ℝ) : (J→ℝ)→ₗ[ℝ]ℝ :=
    { toFun:=fun q=>f q p
      map_add':=by intro a b; unfold f; simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
      map_smul':=by
        intro c a
        simp only [f,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring }
  let Lp (q : J→ℝ) : (I→ℝ)→ₗ[ℝ]ℝ :=
    { toFun:=fun p=>f q p
      map_add':=by intro a b; unfold f; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul':=by
        intro c a
        simp only [f,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hx : X.Nonempty := ⟨Pi.single (Classical.choice inferInstance) 1,gameSimplex_single _⟩
  have hy : Y.Nonempty := ⟨Pi.single (Classical.choice inferInstance) 1,gameSimplex_single _⟩
  have hfx (q : J→ℝ) : Continuous (fun p=>f q p) := by unfold f; fun_prop
  have hfy (p : I→ℝ) : Continuous (fun q=>f q p) := by unfold f; fun_prop
  obtain ⟨q,hq,p,hp,hs⟩:=Sion.exists_isSaddlePointOn (f:=f) hx (gameSimplex_convex J)
    (gameSimplex_compact J)
    (fun p _=>(hfy p).lowerSemicontinuous.lowerSemicontinuousOn X)
    (fun p _=>(Lq p |>.convexOn (gameSimplex_convex J)).quasiconvexOn)
    (gameSimplex_convex I) hy (gameSimplex_compact I)
    (fun q _=>(hfx q).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun q _=>(Lp q |>.concaveOn (gameSimplex_convex I)).quasiconcaveOn)
  refine ⟨p,q,f q p,hp.1,hp.2,hq.1,hq.2,?_,?_⟩
  · intro j
    have hh:=hs (Pi.single j 1) (gameSimplex_single j) p hp
    unfold f at hh ⊢
    simpa [Pi.single_apply,Finset.sum_ite_eq',mul_ite,ite_mul] using hh
  · intro i
    have hh:=hs q hq (Pi.single i 1) (gameSimplex_single i)
    unfold f at hh ⊢
    simpa [Pi.single_apply,Finset.sum_ite_eq',mul_ite,ite_mul] using hh

end DotExplore.MultiOrbit

end
