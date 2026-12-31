import WordComponents.Equations

/-! Concatenating word equations while avoiding finitely many points.
The intervening zero blocks need not be chosen uniformly in the points. -/

noncomputable section
namespace WordComponents
open Polynomial Filter
open scoped Polynomial Topology
variable {Z : Region} {n : ℕ}

private def blankPair (k : ℕ) : PairWord k := (fun _ => false,fun _ => false)

def Eqn.splice (e f : Eqn) (k : ℕ) : Eqn :=
  ⟨_,cat e.u (cat (blankPair k) f.u),cat e.v (cat (blankPair k) f.v)⟩

theorem Eqn.splice_value (e f : Eqn) (k : ℕ) (x y : ℝ) :
    (e.splice f k).atPoint x y =
      e.atPoint x y + x ^ e.n * (x ^ k * f.atPoint x y) := by
  simp only [splice,atPoint,cat_read]
  ring

theorem Eqn.splice_on {e f : Eqn} (he : e.onSet Z) (hf : f.onSet Z) (k : ℕ) :
    (e.splice f k).onSet Z := by
  intro z hz
  rw [splice_value,he z hz,hf z hz,mul_zero,mul_zero,add_zero]

theorem Eqn.splice_avoid (e f : Eqn) {x y : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (he : e.atPoint x y ≠ 0) :
    ∀ᶠ k in atTop, (e.splice f k).atPoint x y ≠ 0 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
  have hh : Tendsto (fun k => (e.splice f k).atPoint x y) atTop (𝓝 (e.atPoint x y)) := by
    simpa only [splice_value,zero_mul,mul_zero,add_zero] using
      tendsto_const_nhds (x := e.atPoint x y) |>.add
        ((h.mul_const (f.atPoint x y)).const_mul (x^e.n))
  exact hh.eventually_ne he

theorem avoid_finite (T : Region) (ht : T.Finite) (hd : Domain T)
    (hw : ∀ z ∈ T, ∃ f : Eqn, f.onSet Z ∧ f.atPoint z.1 z.2 ≠ 0) :
    ∃ e : Eqn, e.onSet Z ∧ ∀ z ∈ T, e.atPoint z.1 z.2 ≠ 0 := by
  induction T,ht using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨0,blankPair 0,blankPair 0⟩,fun _ _ => sub_self _,by simp⟩
  | @insert a T _ ht ih =>
    obtain ⟨e,he,ha⟩ := ih (fun z hz => hd z (Set.mem_insert_of_mem _ hz))
      (fun z hz => hw z (Set.mem_insert_of_mem _ hz))
    by_cases h : e.atPoint a.1 a.2 = 0
    · obtain ⟨f,hf,hf'⟩ := hw a (Set.mem_insert _ _)
      have hp : ∀ᶠ k in atTop, ∀ z ∈ T, (e.splice f k).atPoint z.1 z.2 ≠ 0 :=
        ht.eventually_all.mpr fun z hz =>
          e.splice_avoid f (hd z (Set.mem_insert_of_mem _ hz)) (ha z hz)
      obtain ⟨k,hk⟩ := hp.exists
      refine ⟨e.splice f k,Eqn.splice_on he hf k,?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · rw [Eqn.splice_value,h,zero_add]
        have hn := (hd z (Set.mem_insert _ _)).1.ne'
        exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ hn) hf')
      · exact hk z hz
    · refine ⟨e,he,?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact h
      · exact ha z hz

end WordComponents
