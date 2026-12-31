import WordComponents.Square
import WordComponents.Equations
import MahlerCurves.Select
import Mathlib.Order.Interval.Set.Infinite

/-! A graph with an infinite projection, selected at the same time
for all lengths and for every strict Mahler threshold. -/

noncomputable section
namespace WordComponents
open Polynomial MahlerCurves
open scoped Polynomial RealInnerProductSpace
variable {n : ℕ} {a t b : ℝ} {p : ℤ[X]}

open Submodule

structure SquareLift (a t : ℝ) (Z : Region) : Prop where
  dom : Domain Z
  broad : Broad Z
  through : (a,t) ∈ Z
  refine : ∀ {n : ℕ} {p : ℤ[X]} {b : ℝ} {L : Submodule ℤ (Plane n)},
    Common a p → 0 < b → b < measure p → Optimal (kernel n a t) b L →
    ∀ u v : PairWord n, out L (square u) = out L (square v) → observe Z u = observe Z v

theorem broad_graph (F G : ℝ[X]) (hn : G ≠ 0) : Broad (graph F G) := by
  apply Set.Infinite.mono _ ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).diff
    (finite_setOf_isRoot hn))
  intro x hx
  have hx' : G.eval x ≠ 0 := fun h => hx.2 (IsRoot.def.mpr h)
  refine ⟨(x,-F.eval x/G.eval x),⟨hx.1,F,G,mul_comm _ _,hx',?_⟩,rfl⟩
  dsimp
  field_simp
  ring

theorem regular_square (ha : a ∈ Set.Ioo 0 1) (hp : Common a p) (w : Plane n)
    (hw : Retained (measure p) a t w) (hd : (Bcol n w).eval a ≠ 0) :
    SquareLift a t (graph (Acol n w) (Bcol n w)) := by
  have he : (Acol n w).eval a + (Bcol n w).eval a * t = 0 := by
    obtain ⟨_,_,_,L,hL,h⟩ := hw
    exact (kernel_mem.mp (hL.sub h)).2
  have hn : Bcol n w ≠ 0 := fun h => hd (by rw [h,eval_zero])
  refine ⟨fun _ h => h.1,broad_graph _ _ hn,⟨ha,Acol n w,Bcol n w,mul_comm _ _,hd,he⟩,?_⟩
  intro j q c V hq hc hc' hV x y h
  have hk : minor (square x - square y) w = 0 := by
    apply minor_closed (L := V) w
    · exact fun v hv => mixed_minor hq hp ⟨c,hc,hc',V,hV,hv⟩ hw
    · exact (out_zero _ _).mp (by rw [map_sub,h,sub_self])
  funext z
  apply square_rel.mpr
  exact ⟨Submodule.sub_mem _ (square_integral x) (square_integral y),
    vanishes hn (sub_eq_zero.mp hk) z.property⟩

theorem select_square (ha : a ∈ Set.Ioo 0 1) (t : ℝ) : ∃ Z, SquareLift a t Z := by
  by_cases h : ∃ (p : ℤ[X]) (m : ℕ) (u : Plane m), Common a p ∧
    Retained (measure p) a t u ∧ u ≠ 0
  · obtain ⟨p,m,u,hp,hu,hu'⟩ := h
    obtain ⟨w,hw,hd⟩ := hp.regular_row hu hu'
    exact ⟨_,regular_square ha hp w hw hd⟩
  · refine ⟨graph (C (-t)) 1,fun _ h => h.1,broad_graph _ _ one_ne_zero,
      ⟨ha,C (-t),1,mul_comm _ _,by simp,by simp⟩,?_⟩
    intro k q c V hq hpos hlt hV x y hy
    have hb : V = ⊥ := eq_bot_iff.mpr fun v hv => (Submodule.mem_bot _).mpr (by
      by_contra hn
      exact h ⟨q,k,v,hq,⟨c,hpos,hlt,V,hV,hv⟩,hn⟩)
    have he : square x - square y ∈ hull V := (out_zero _ _).mp (by rw [map_sub,hy,sub_self])
    rw [hb] at he
    have hz : hull (⊥ : Submodule ℤ (Plane k)) = ⊥ := by simp [hull]
    rw [hz,Submodule.mem_bot] at he
    funext z
    apply square_rel.mpr
    rw [he]
    exact Submodule.zero_mem _

end WordComponents
