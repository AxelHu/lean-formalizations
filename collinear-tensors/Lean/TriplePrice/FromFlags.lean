module
public import TriplePrice.EnlargePlaces

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


open Flags

variable {K T : Type*} [Field K] [Fintype T] {γ : A → Γ}

theorem entropy_nonneg {I : Type*} [Fintype I] {p : I → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) : 0 ≤ entropy p := by
  apply neg_nonneg.mpr
  exact sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hn _)
    (Real.log_nonpos (hn i) ((single_le_sum (f := p) (fun i _ => hn i) hi).trans_eq hp))

theorem ordinary_bounds {D : ℝ} {H : Block γ → ℝ} {P : V → Scale → Block γ → ℝ}
    {σ : T → ℝ} {q : T → A → ℝ} {w : V → ℝ} {m : V → A → ℝ} {bad : Finset V}
    (hD : 0 < D) (hw : ∀ v, 0 < w v) (hσ : ∀ τ, 0 ≤ σ τ)
    (hq : ∀ τ a, 0 < q τ a)
    (hp : ∀ v (t : Scale) b, P v t b ≤ H b + t.val * blockContent (m v) b)
    (ht : Tested K D H P σ q w)
    (ho : Ordinary D H P σ q w m bad) : Bounded H := by
  choose _u A₀ hA using fun i => arch_bounded (γ := γ) _ (hq i)
  choose _v C hC using fun v => costs_bounded (γ := γ) (m v)
  let t := fun _ : V => (⟨1, zero_lt_one⟩ : Scale)
  refine ⟨0, ((∑ i, σ i * A₀ i) + ∑ v ∈ bad, w v * C v) * (2*D), ?_⟩
  intro b
  constructor
  · obtain ⟨F,hF⟩ := ht b
    obtain ⟨k,x,y,n,G,a,p,z,r,ha,_,_,hn,hm,_,he,_⟩ := hF F (Subset.refl F) t
    have h : 0 ≤ (b.n : ℝ) * H b := by
      rw [← he]
      exact sum_nonneg fun i _ => mul_nonneg (ha i) (entropy_nonneg (hn i) (hm i))
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast b.pos)
  have hl : 0 ≤ ∑ v ∈ bad, w v * penalty H P m t b v :=
    sum_nonneg fun v _ => mul_nonneg (hw v).le
      (div_nonneg (sub_nonneg.mpr (hp v (t v) b)) (t v).property.le)
  have hh := sub_nonneg.mp (hl.trans (ho b bad (Subset.refl _) t))
  rw [← div_le_iff₀ (mul_pos zero_lt_two hD)]
  exact hh.trans (add_le_add
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i b).2 (hσ i))
    (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hC v b).2 (hw v).le))

/-- From the degree, local exterior and dual inputs for finite diagrams
to the full sum over places at a prescribed mean. -/
theorem prescribed_from_flags (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hμ : (fibre (fun a => δ (γ a)) μ).Nonempty)
    (D : ℝ) (hD : 0 < D) (H : Block γ → ℝ) (P : V → Scale → Block γ → ℝ)
    (σ : T → ℝ) (q : T → A → ℝ) (w : V → ℝ) (m : V → A → ℝ) (bad : Finset V)
    (hσ : ∀ i, 0 ≤ σ i) (hσ₁ : ∑ i, σ i = 1) (hq : ∀ i a, 0 < q i a)
    (hw : ∀ v, 0 < w v) (hz : ∀ v ∉ bad, ∀ a, m v a = 0)
    (hp : ∀ v (t : Scale) b, t.val * blockContent (m v) b ≤ P v t b ∧
      P v t b ≤ H b + t.val * blockContent (m v) b)
    (ht : Tested K D H P σ q w) :
    let z := fun a => δ (γ a)
    let d := distance (γ := γ) δ μ
    let g := loss d H P fun v => roof z μ (m v)
    (∀ v t, 0 ≤ g v t) ∧
    (∀ v, BddAbove (Set.range (g v))) ∧
    Summable (fun v => w v * sSup (Set.range (g v))) ∧
    0 ≤ (∑' v, w v * sSup (Set.range (g v))) ∧
    (∑' v, w v * sSup (Set.range (g v))) ≤
      archMean z μ σ q + finiteMean z μ w m bad - profile d H / (2*D) := by
  have hp' := fun v t b => (hp v t b).2
  have ho := ordinary hD hw hσ hσ₁ hz hp' ht
  have hh := ordinary_bounds hD hw hσ hq hp' ht ho
  exact prescribed γ δ μ hμ D hD H P σ q w m bad hσ hq hw hz hh hp ho

end TriplePrice.Mean
