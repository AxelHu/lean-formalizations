import TreeEntropy

/-! Find one parameter by solving a finite equation at factorial levels.
At the limit the expected log width per step is minus the entropy. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real Filter Topology

def Level (n : ℕ) : Set ℝ := bracket ∩ (fun p => mean p n) ⁻¹' Set.Icc 0 (log 3)

def tests (n : ℕ) := ⋂ k : ℕ, ⋂ _ : k ≤ n, Level k

def Centered (p : ℝ) := Range p ∧ ∀ n : ℕ, 0 ≤ mean p n ∧ mean p n ≤ log 3

def CriticalRate (p : ℝ) := Range p ∧
  Tendsto (fun n : ℕ => scaleSum p n / n) atTop (𝓝 (-ent p))

theorem tests_closed (n : ℕ) : IsClosed (tests n) := by
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    (cont_mean k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc

theorem tests_nonempty (n : ℕ) : (tests n).Nonempty := by
  obtain ⟨p,hp,root⟩ := finite_root n.factorial
  refine ⟨p,Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun le => ⟨hp,?_⟩⟩
  change 0 ≤ mean p k ∧ mean p k ≤ log 3
  by_cases z : k = 0
  · rw [z,mean_zero]
    exact ⟨le_rfl,log_nonneg (by norm_num)⟩
  obtain ⟨m,eq⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero z) le
  have pm : 0 < (m:ℝ) := by
    have t := Nat.factorial_pos n
    rw [eq] at t
    exact_mod_cast Nat.pos_of_mul_pos_left t
  rw [eq] at root
  obtain ⟨l,r⟩ := (in_range hp).multiples k m
  rw [root] at l r
  exact ⟨nonneg_of_mul_nonneg_right r pm,sub_nonpos.mp (nonpos_of_mul_nonpos_right l pm)⟩

theorem centered_exists : ∃ p ∈ bracket, Centered p := by
  have cp : IsCompact (tests 0) := by
    refine (show IsCompact bracket from isCompact_Icc).of_isClosed_subset (tests_closed 0) ?_
    intro p hp
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hp 0) le_rfl).1
  have dec (n : ℕ) : tests (n+1) ⊆ tests n := by
    intro p hp
    exact Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun le =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hp k) (le.trans (Nat.le_succ n))
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    tests dec tests_nonempty cp tests_closed
  have each (n : ℕ) : p ∈ Level n :=
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hp n) n) le_rfl
  exact ⟨p,(each 0).1,in_range (each 0).1,fun n => (each n).2⟩

variable {p : ℝ}

theorem Centered.gap (c : Centered p) :
    Tendsto (fun n : ℕ => mean p n / n) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun n => div_nonneg (c.2 n).1 (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (c.2 n).2 (Nat.cast_nonneg n))

theorem Centered.rate (c : Centered p) : CriticalRate p := by
  refine ⟨c.1,?_⟩
  have h := (tendsto_const_nhds (x := -ent p)).sub c.gap
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne : (n:ℝ) ≠ 0 := by positivity
  rw [c.1.formula]
  field_simp
  ring

theorem Centered.strict (c : Centered p) : p < 1/3 := by
  refine lt_of_le_of_ne c.1.2 ?_
  rintro rfl
  have t := (c.1.bounds 1).2
  rw [Nat.cast_one,one_mul] at t
  exact (not_lt.mpr (c.2 1).1) (t.trans_lt upper_sign)

end Critical.Cantor.Walk
