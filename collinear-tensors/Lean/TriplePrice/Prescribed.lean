module
public import TriplePrice.RoofIdentity
public import TriplePrice.BlockTilts
public import TriplePrice.MeanTransfer

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


variable {γ : A → Γ} {I : Type*} [Fintype I]

def distance (δ : Γ →+ (J → ℝ)) (μ : J → ℝ) (b : Block γ) :=
  error (average δ b) μ

def height (σ : I → ℝ) (q : I → A → ℝ) (b : Block γ) :=
  ∑ i, σ i * arch (q i) b

def finiteHeight (S : Finset V) (w : V → ℝ) (m : V → A → ℝ) (b : Block γ) :=
  ∑ v ∈ S, w v * blockContent (m v) b

def archMean (z : A → J → ℝ) (μ : J → ℝ) (σ : I → ℝ) (q : I → A → ℝ) :=
  ∑ i, σ i * archRoof z (q i) μ

def finiteMean (z : A → J → ℝ) (μ : J → ℝ) (w : V → ℝ) (m : V → A → ℝ)
    (S : Finset V) :=
  ∑ v ∈ S, w v * roof z μ (m v)

theorem scale_bounds (m : A → ℝ) (t : Scale) (P H : Block γ → ℝ)
    (hH : Bounded H) (h : ∀ b,
      t.val * blockContent m b ≤ P b ∧ P b ≤ H b + t.val * blockContent m b) :
    Bounded P := by
  obtain ⟨_, M, hM⟩ := hH
  obtain ⟨l, u, h'⟩ := costs_bounded (γ := γ) m
  refine ⟨t.val * l, M + t.val * u, fun b =>
    ⟨(mul_le_mul_of_nonneg_left (h' b).1 t.property.le).trans (h b).1, ?_⟩⟩
  exact (h b).2.trans (add_le_add (hM b).2 (mul_le_mul_of_nonneg_left (h' b).2 t.property.le))

def penalty (H : Block γ → ℝ) (P : V → Scale → Block γ → ℝ) (m : V → A → ℝ)
    (t : V → Scale) (b : Block γ) (v : V) :=
  (H b + (t v).val * blockContent (m v) b - P v (t v) b) / (t v).val

/-- The hypothesis is the ordinary half correction on each actual block.
The exceptional set need only support the original coefficient content.
Individual blocks may have arbitrarily many additional places of loss. -/
def Ordinary (D : ℝ) (H : Block γ → ℝ) (P : V → Scale → Block γ → ℝ)
    (σ : I → ℝ) (q : I → A → ℝ) (w : V → ℝ) (m : V → A → ℝ) (bad : Finset V) :=
  ∀ b, ∀ S : Finset V, bad ⊆ S → ∀ t : V → Scale,
    ∑ v ∈ S, w v * penalty H P m t b v ≤
      height σ q b + finiteHeight bad w m b - H b / (2*D)

theorem cancel {D : ℝ} {H : Block γ → ℝ} {P : V → Scale → Block γ → ℝ}
    {σ : I → ℝ} {q : I → A → ℝ} {w : V → ℝ} {m : V → A → ℝ} {bad : Finset V}
    (hz : ∀ v ∉ bad, ∀ a, m v a = 0) (ho : Ordinary D H P σ q w m bad)
    (S : Finset V) (hs : bad ⊆ S) (t : V → Scale) (b : Block γ) :
    ∑ v ∈ S, w v / (t v).val * (H b - P v (t v) b) ≤
      height σ q b - (1/(2*D)) * H b := by
  have he : finiteHeight bad w m b = finiteHeight S w m b := by
    unfold finiteHeight
    exact sum_subset hs fun v _ hv => by rw [empty_content _ (hz v hv), mul_zero]
  have hi (v) : w v * penalty H P m t b v =
      w v / (t v).val * (H b - P v (t v) b) + w v * blockContent (m v) b := by
    rw [penalty, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (t v).property.ne',
      add_mul, div_mul_cancel₀ _ (t v).property.ne']
    ring
  have h := ho b S hs t
  rw [he, finiteHeight] at h
  simp only [hi, sum_add_distrib] at h
  rw [show 1 / (2*D) * H b = H b / (2*D) by ring]
  linarith only [h]

/-- The full passage to the prescribed mean, with independent positive
scales at arbitrary finite places and torsion-sensitive block labels. -/
theorem prescribed (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hμ : (fibre (fun a => δ (γ a)) μ).Nonempty)
    (D : ℝ) (hD : 0 < D) (H : Block γ → ℝ) (P : V → Scale → Block γ → ℝ)
    (σ : I → ℝ) (q : I → A → ℝ) (w : V → ℝ) (m : V → A → ℝ) (bad : Finset V)
    (hσ : ∀ i, 0 ≤ σ i) (hq : ∀ i a, 0 < q i a) (hw : ∀ v, 0 < w v)
    (hz : ∀ v ∉ bad, ∀ a, m v a = 0) (hH : Bounded H)
    (hp : ∀ v (t : Scale) b, t.val * blockContent (m v) b ≤ P v t b ∧
      P v t b ≤ H b + t.val * blockContent (m v) b)
    (ho : Ordinary D H P σ q w m bad) :
    let z := fun a => δ (γ a)
    let d := distance (γ := γ) δ μ
    let g := loss d H P fun v => roof z μ (m v)
    (∀ v t, 0 ≤ g v t) ∧
    (∀ v, BddAbove (Set.range (g v))) ∧
    Summable (fun v => w v * sSup (Set.range (g v))) ∧
    0 ≤ (∑' v, w v * sSup (Set.range (g v))) ∧
    (∑' v, w v * sSup (Set.range (g v))) ≤
      archMean z μ σ q + finiteMean z μ w m bad - profile d H / (2*D) := by
  intro z d g
  have hd : Approaches d := approach γ δ μ hμ
  have ha : Above d (height (γ := γ) σ q) (archMean z μ σ q) :=
    Above.sum univ (fun i b => σ i * arch (q i) b)
      (fun i => σ i * archRoof z (q i) μ)
      fun i _ => (arch_upper δ μ hμ _ (hq i)).scale (hσ i)
  have hP (v) (t) := scale_bounds _ t _ _ hH (hp v t)
  have hg (v t) : 0 ≤ g v t :=
    loss_nonneg hd hH P (fun v => roof z μ (m v)) v t (hP v t)
      (block_upper δ μ hμ (m v)) (fun b => (hp v t b).2)
  have hc (v) (hv : v ∉ bad) : roof z μ (m v) = 0 := by
    obtain ⟨ξ,_,he⟩ := (maximize hμ (m v)).1
    rw [← he]
    simp [content, hz v hv]
  refine ⟨hg, ?_⟩
  rw [show profile d H / (2 * D) = 1/(2*D)*profile d H by ring]
  exact transfer hd hH ha P hP w _ hw bad hc hg _ (one_div_pos.mpr (mul_pos zero_lt_two hD))
    (cancel hz ho)

end TriplePrice.Mean
