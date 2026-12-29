import SharpTour
import SharpBudget

/-!
## The first return has an exponential tail

The group need not act transitively on the ambient state space. The
finite sweep from SharpTour only has to cover states in the support.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G] {q : I → G}

def survive (q : I → G) (n : ℕ) : Set (ℕ → I) :=
  {u | ∀ k, 0 < k → k ≤ n → state q (readWord u k) ≠ 1}

theorem survive_anti (q : I → G) : Antitone (survive q) :=
  fun _ _ le _ h k hk kn => h k hk (kn.trans le)

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

theorem survive_past (hq : Continuous q) (n : ℕ) : PastEvent (survive q n) n := by
  constructor
  · unfold survive
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro k
    by_cases h : 0 < k ∧ k ≤ n
    · simp only [h.1,h.2,true_implies]
      exact ((isOpen_discrete ({1} : Set G)ᶜ).preimage
        (continuous_state hq k)).measurableSet
    · by_cases pk : 0 < k
      · have nk : ¬ k ≤ n := fun le => h ⟨pk,le⟩
        simp [nk]
      · simp [pk]
  · intro u v eq
    have e (k) (le : k ≤ n) : readWord u k = readWord v k :=
      read_fixed (fun i hi => eq i (hi.trans_le le))
    exact ⟨fun h k pk kn => by rw [← e k kn]; exact h k pk kn,
      fun h k pk kn => by rw [e k kn]; exact h k pk kn⟩

variable [Finite G]

theorem survive_step (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] (n N : ℕ) :
    iid p (survive q (n+N)) ≤ iid p (survive q n) * iid p (sweep p q N)ᶜ := by
  rw [← fresh p (survive_past hq n) (open_sweep hq p N).measurableSet.compl]
  apply measure_mono_ae
  filter_upwards [typical_support (MeasurePreserving.id (iid p))] with u supp
  intro h
  refine ⟨survive_anti q (Nat.le_add_right n N) h, ?_⟩
  intro good
  obtain ⟨k,pos,le,eq⟩ := good (state q (readWord u n)) ⟨_,supp n,rfl⟩
  apply h (n+k) (by omega) (Nat.add_le_add_left le n)
  rwa [read_split,state_append]

theorem rate_root {r : ℝ≥0∞} (lt : r < 1) (N : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ r ≤ ENNReal.ofReal ((b^N)^2) := by
  have fin : r ≠ ⊤ := (lt.trans ENNReal.one_lt_top).ne
  have rt : r.toReal < 1 := ENNReal.ofReal_lt_one.mp (by rwa [ENNReal.ofReal_toReal fin])
  have lim : Tendsto (fun b : ℝ => (b^N)^2) (𝓝[<] 1) (𝓝 1) := by
    have t : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow] using (t.pow N).pow 2
  obtain ⟨b,hb,small,big⟩ := (((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio 1))).and
    ((show ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 from self_mem_nhdsWithin).and
      (lim.eventually_const_lt rt))).exists
  exact ⟨b,hb,small, (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal big.le)⟩

theorem return_tail (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∃ b, Tail p (survive q) b := by
  obtain ⟨N,pN,hit⟩ := sweep_pos hq p
  have lt : iid p (sweep p q N)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (open_sweep hq p N).measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hit.ne'
  obtain ⟨b,hb,hu,cmp⟩ := rate_root lt N
  have mul (k : ℕ) : iid p (survive q (k*N)) ≤ ENNReal.ofReal ((b^(k*N))^2) := by
    induction k with
    | zero => simpa using prob_le_one (μ := iid p) (s := survive q 0)
    | succ k ih =>
      rw [Nat.succ_mul,pow_add,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
      exact (survive_step hq p _ _).trans (mul_le_mul' ih cmp)
  refine ⟨fun n => b^n / b^N, survive_past hq, fun _ => by positivity,
    (summable_geometric_of_lt_one hb.le hu).div_const _,?_⟩
  intro i
  have low := Nat.div_mul_le_self i N
  have up : i ≤ (i/N)*N+N := by
    have div := Nat.div_add_mod i N
    have m := Nat.mod_lt i pN
    rw [mul_comm] at div
    omega
  refine (measure_mono (survive_anti q low)).trans ((mul _).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have cmp' : b^((i/N)*N) ≤ b^i / b^N := by
    rw [le_div_iff₀ (by positivity), ←pow_add]
    exact pow_le_pow_of_le_one hb.le hu.le up
  exact pow_le_pow_left₀ (by positivity) cmp' 2

end FlagRecovery.Barrier.Passage.Sharp
end
