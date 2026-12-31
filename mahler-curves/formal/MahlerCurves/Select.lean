import MahlerCurves.Graph

/-! A single curve works at every strict subthreshold and at every
length. The same selection covers the case of a transcendental ratio. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

variable {a t b : ℝ} {p q : ℤ[X]}

structure Lift (a t : ℝ) (s : Region) : Prop where
  allowed : Admissible s
  through : (a,t) ∈ s
  refine : ∀ {n : ℕ} {p : ℤ[X]} {b : ℝ} {L : Submodule ℤ (Plane n)},
    Common a p → 0 < b → b < measure p → Optimal (kernel n a t) b L →
    ∀ u v : Word n, out L (code u) = out L (code v) → reading s u = reading s v

theorem Retained.weaken {M N : ℝ} {u : Plane n} (hu : Retained M a t u)
    (hm : M ≤ N) : Retained N a t u := by
  obtain ⟨b,hb,hb',h⟩ := hu
  exact ⟨b,hb,hb'.trans_le hm,h⟩

theorem mixed_minor (hp : Common a p) (hq : Common a q) {u : Plane n} {v : Plane m}
    (hu : Retained (measure p) a t u) (hv : Retained (measure q) a t v) :
    minor u v = 0 := by
  rcases le_total (measure p) (measure q) with h|h
  · exact hq.rigid (hu.weaken h) hv
  · exact hp.rigid hu (hv.weaken h)

theorem select_regular (ha : a ∈ Set.Ioo 0 1) (hp : Common a p) (w : Plane m)
    (hw : Retained (measure p) a t w) (hd : (Bcol m w).eval a ≠ 0) :
    ∃ s, Lift a t s := by
  have he : (Acol m w).eval a + (Bcol m w).eval a * t = 0 := by
    obtain ⟨_,_,_,L,hL,h⟩ := hw
    exact (kernel_mem.mp (hL.sub h)).2
  have hn : Bcol m w ≠ 0 := fun h => hd (by rw [h,eval_zero])
  have hk {j : ℕ} {q : ℤ[X]} {c : ℝ} {V : Submodule ℤ (Plane j)}
      (hq : Common a q) (hc : 0 < c) (hc' : c < measure q) (hV : Optimal (kernel j a t) c V)
      (x y : Word j) (h : out V (code x) = out V (code y)) :
      minor (code x - code y) w = 0 := by
    apply minor_closed (L := V) w
    · exact fun v hv => mixed_minor hq hp ⟨c,hc,hc',V,hV,hv⟩ hw
    · exact (out_zero _ _).mp (by rw [map_sub,h,sub_self])
  by_cases h : ∃ (j : ℕ) (u v : Word j), u ≠ v ∧ minor (code u - code v) w = 0
  · obtain ⟨j,u,v,hne,hc⟩ := h
    let r := code u - code v
    have hg := denominator (sub_ne_zero.mpr (code_injective.ne hne)) hn hc
    refine ⟨graph (Acol j r) (Bcol j r),Or.inr ⟨j,u,v,hg,rfl⟩,
      ⟨ha,Acol m w,Bcol m w,sub_eq_zero.mp hc,hd,he⟩,?_⟩
    intro k q c V hq hpos hlt hV x y hy
    have hh := sub_eq_zero.mp (hk hq hpos hlt hV x y hy)
    have hr : Acol m w * Bcol j r = Bcol m w * Acol j r :=
      (mul_comm ..).trans ((sub_eq_zero.mp hc).symm.trans (mul_comm ..))
    exact graph_eq hg (cross hn hr hh)
  · refine ⟨{z | z.1 = a},Or.inl ⟨a,ha,rfl⟩,rfl,?_⟩
    intro k q c V hq hpos hlt hV x y hy
    have hh : x = y := by
      by_contra hxy
      exact h ⟨k,x,y,hxy,hk hq hpos hlt hV x y hy⟩
    rw [hh]

theorem select (ha : a ∈ Set.Ioo 0 1) (t : ℝ) : ∃ s, Lift a t s := by
  classical
  by_cases h : ∃ (p : ℤ[X]) (m : ℕ) (u : Plane m), Common a p ∧
    Retained (measure p) a t u ∧ u ≠ 0
  · obtain ⟨p,m,u,hp,hu,hu'⟩ := h
    obtain ⟨w,hw,hd⟩ := hp.regular_row hu hu'
    exact select_regular ha hp w hw hd
  · refine ⟨{z | z.1 = a},Or.inl ⟨a,ha,rfl⟩,rfl,?_⟩
    intro k q c V hq hpos hlt hV x y hy
    have hb : V = ⊥ := eq_bot_iff.mpr fun v hv => (Submodule.mem_bot _).mpr (by
      by_contra hn
      exact h ⟨q,k,v,hq,⟨c,hpos,hlt,V,hV,hv⟩,hn⟩)
    have he : code x - code y ∈ hull V := (out_zero _ _).mp (by rw [map_sub,hy,sub_self])
    rw [hb] at he
    have hz : hull (⊥ : Submodule ℤ (Plane k)) = ⊥ := by simp [hull]
    rw [hz,Submodule.mem_bot] at he
    rw [code_injective (sub_eq_zero.mp he)]

end MahlerCurves
