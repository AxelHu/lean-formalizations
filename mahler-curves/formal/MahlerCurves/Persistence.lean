import MahlerCurves.Optimum

/-! An optimal subgroup at any smaller scale survives in the real
span of an optimum after every compatible integral contraction. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {K V : Submodule ℤ E} {K' V' : Submodule ℤ F} {b c : ℝ}

structure StableAt (b : ℝ) (L : Submodule ℤ E) : Prop where
  discrete : DiscreteTopology L
  bound : ∀ T ≤ L, b ^ rk T ≤ disc T

theorem Optimal.stable (h : Optimal K b V) (hi : IntPairing K) (hb : 0 < b) :
    StableAt b (high (out V) K) := by
  have hd : DiscreteTopology (high (out V) K) := by
    apply discrete_of_norm hb
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := (high_mem _ _ _).mp hx
    have h₀ : 0 < sqVol (out V ∘ fun _ : Unit => y) := by
      change 0 < sqVol (fun _ : Unit => out V y)
      rw [sqVol_one]
      exact pow_pos (norm_pos_iff.mpr hn) 2
    have ht := h.residual hi hb _ (fun _ : Unit => hy) (independent_of_sqVol h₀)
    change b ^ Fintype.card Unit ≤ sqVol (fun _ : Unit => out V y) at ht
    simpa only [sqVol_one,Fintype.card_unit,pow_one] using ht
  refine ⟨hd,?_⟩
  intro T hT
  letI := discrete_down hT
  let a := Module.finBasis ℤ T
  choose v hv hy using fun i => (high_mem _ _ _).mp (hT (rows_mem a i))
  have hh : out V ∘ v = rows a := funext hy
  have hr := h.residual hi hb v hv (by rw [hh]; exact rows_independent a)
  rwa [hh,← disc_eq,Fintype.card_fin] at hr

theorem Optimal.inside (h : Optimal K b V) (hb : 0 < b)
    {L : Submodule ℤ E} (hl : L ≤ V) {r : ℕ} (hr : rk V = rk L + r) :
    disc V ≤ disc L * b^r := by
  have hu := h.cost L (hl.trans h.sub)
  rw [hr,pow_add] at hu
  apply le_of_mul_le_mul_right _ (pow_pos hb (rk L))
  exact hu.trans_eq (by ring)

theorem Optimal.transport (h : Optimal K b V) (hi : IntPairing K)
    (h' : Optimal K' c V') (hi' : IntPairing K')
    (hb : 0 < b) (hbc : b < c) (f : E →ₗ[ℝ] F)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hm : ∀ x ∈ V, f x ∈ K') :
    ∀ x ∈ V, f x ∈ hull V' := by
  have hs := h'.stable hi' (hb.trans hbc)
  letI := hs.discrete
  letI := (hi.down h.sub).discrete
  let g := (out V').comp f
  have hsub : high g V ≤ high (out V') K' := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (high_mem _ _ _).mp hy
    exact (high_mem _ _ _).mpr ⟨f x,hm x hx,rfl⟩
  letI := discrete_down hsub
  obtain ⟨hd,hr⟩ := disc_contract g V (fun x => (out_bound _ _).trans (hf x))
  have hu := h.inside hb (low_le g V) hr
  have hl := hs.bound _ hsub
  have hh : c ^ rk (high g V) ≤ b ^ rk (high g V) := by
    exact hl.trans (le_of_mul_le_mul_left (hd.trans hu) (disc_pos (low g V)))
  have he : rk (high g V) = 0 := by
    by_contra hn
    exact hh.not_gt (pow_lt_pow_left₀ hbc hb.le hn)
  have hz : hull (high g V) = ⊥ := Submodule.finrank_eq_zero.mp
    ((hull_rank _).trans he)
  intro x hx
  have hx' : g x ∈ hull (high g V) := subset_span ((high_mem _ _ _).mpr ⟨x,hx,rfl⟩)
  rw [hz,Submodule.mem_bot] at hx'
  exact (out_zero V' _).mp hx'

end MahlerCurves
