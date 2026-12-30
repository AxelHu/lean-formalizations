import JumpLimit

/-! The unrestricted finite-support operator on the real line. -/

noncomputable section
namespace FlagRecovery.Hinge
open Set Finset

def returns (g : ℝ → ℝ) (V x : ℝ) :=
  {r | ∃ S p, Law S p ∧ avg S p id = x ∧ spread S p ≤ V ∧ payoff S p g = r}

def K (g : ℝ → ℝ) (V x : ℝ) := sSup (returns g V x)

variable {g : ℝ → ℝ} {V x y : ℝ}

theorem available (hV : 0 ≤ V) (g : ℝ → ℝ) (x : ℝ) : g (sq x) ∈ returns g V x := by
  obtain ⟨l,q,_,v⟩ := singleton x
  exact ⟨_,_,l,q,v.le.trans hV,by simp [payoff,avg]⟩

theorem returns_bound (decr : AntitoneOn g (Ici 0)) {r : ℝ} (h : r ∈ returns g V x) :
    r ≤ g 0 := by
  obtain ⟨S,p,law,_,_,rfl⟩ := h
  exact (law.mono (f := fun z => g (sq z)) (g := fun _ => g 0)
    (fun z _ => decr (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sq_nonneg z)) (sq_nonneg z))).trans_eq (law.const _)

theorem feasible (decr : AntitoneOn g (Ici 0)) {r : ℝ} (h : r ∈ returns g V x) :
    r ≤ K g V x :=
  le_csSup ⟨g 0, fun _ => returns_bound decr⟩ h

theorem least (hV : 0 ≤ V) {c : ℝ} (h : ∀ r ∈ returns g V x, r ≤ c) :
    K g V x ≤ c :=
  csSup_le ⟨_,available hV g x⟩ h

theorem scale {c : ℝ} (hc : c ≠ 0) (S : Finset ℝ) (p : ℝ → ℝ) (law : Law S p) :
    ∃ T q, Law T q ∧ (∀ f, avg T q f = avg S p (fun y => f (c*y))) ∧
      avg T q id = c*avg S p id ∧ spread T q = c^2*spread S p := by
  let T := S.image (fun x => c*x)
  let q := fun y => p (y/c)
  have inj : Set.InjOn (fun x => c*x) S :=
    fun _ _ _ _ e => mul_left_cancel₀ hc e
  have eq : ∀ f, avg T q f = avg S p (fun y => f (c*y)) := by
    intro f
    unfold avg T
    rw [Finset.sum_image inj]
    simp only [q,mul_div_cancel_left₀ _ hc]
  have mean : avg T q id = c*avg S p id := by
    rw [eq]; exact avg_mul _ _ _ id
  refine ⟨T,q,⟨?_,?_⟩,eq,mean,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simpa only [q,mul_div_cancel_left₀ _ hc] using law.pos i hi
  · simpa only [avg,mul_one,law.total] using eq (fun _ => 1)
  rw [spread,eq,mean,spread]
  have qeq : (fun y => sq (c*y)) = (fun y => c^2*sq y) := by
    funext y
    exact mul_pow c y 2
  rw [qeq,avg_mul,mul_pow,mul_sub]

theorem contract (decr : AntitoneOn g (Ici 0)) (hV : 0 ≤ V)
    (hx : 0 ≤ x) (xy : x ≤ y) : K g V y ≤ K g V x := by
  apply least hV
  intro a ha
  rcases hx.eq_or_lt with rfl|pos
  · exact (returns_bound decr ha).trans (by simpa only [sq,zero_pow (show 2 ≠ 0 by decide)] using feasible decr (available hV g 0))
  obtain ⟨S,p,law,eq,cap,rfl⟩ := ha
  have hy := pos.trans_le xy
  let c := x/y
  have cp : 0 < c := div_pos pos hy
  have ch : c ≤ 1 := (div_le_one hy).mpr xy
  have sqle : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ cp.le ch 2
  obtain ⟨T,q,d,b,m,v⟩ := scale cp.ne' S p law
  have out : avg T q id = x := m.trans (by rw [eq];exact div_mul_cancel₀ x hy.ne')
  have low : spread T q ≤ V := by
    rw [v]
    exact (mul_le_of_le_one_left law.spread_nonneg sqle).trans cap
  refine le_trans ?_ (feasible decr (show payoff T q g ∈ returns g V x from
    ⟨_,_,d,out,low,rfl⟩))
  unfold payoff
  rw [b]
  apply law.mono
  intro i _
  change g (sq i) ≤ g (sq (c*i))
  unfold sq
  apply decr (mem_Ici.mpr (sq_nonneg (c*i))) (mem_Ici.mpr (sq_nonneg i))
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) sqle

theorem even (decr : AntitoneOn g (Ici 0)) (hV : 0 ≤ V) (x : ℝ) :
    K g V (-x) = K g V x := by
  have f : ∀ z, K g V z ≤ K g V (-z) := by
    intro z
    apply least hV
    rintro _ ⟨S,p,law,eq,cap,rfl⟩
    obtain ⟨T,q,d,b,m,v⟩ := scale (show (-1:ℝ) ≠ 0 by norm_num) S p law
    apply feasible decr
    refine ⟨_,_,d,?_,?_,?_⟩
    · rw [m,eq,neg_one_mul]
    · simpa only [v,neg_one_sq,one_mul] using cap
    unfold payoff
    rw [b];simp only [sq,neg_one_mul,neg_sq]
  exact le_antisymm (by simpa only [neg_neg] using f (-x)) (f x)

end FlagRecovery.Hinge
