module
public import MultiOrbit.FiniteWitnessRows

@[expose] public section

open scoped BigOperators
namespace DotExplore.MultiOrbit
variable {T S C : Type*} [DecidableEq T] [Fintype C]

/-- A bounded row-witness expansion either stabilizes the whole optimal
law set or strictly changes the two-level value. The finite code type
bounds how often the latter can occur. -/
theorem bounded_finite_witness
    (f : T→S→ℝ) (v : S→ℝ) (t0 : T)
    (g : (E : Finset T)→OptimalGame f v (insert t0 E))
    (code : Finset T→C)
    (hcode : ∀ E F,code E=code F→((g E).α,(g E).β)=((g F).α,(g F).β))
    (M : ℕ)
    (hrows : ∀ E,∃ J : Finset T,J.card≤M ∧
      ∀ r,PrimalOn f (insert t0 E) (g E).α r→lawExpect v r=(g E).β→
        (∀ t∈J,lawExpect (f t) r≤(g E).α)→IsPrimal f (g E).α r) :
    ∃ E : Finset T,E.card≤Fintype.card C*M ∧
      (∀ r,PrimalOn f (insert t0 E) (g E).α r→lawExpect v r=(g E).β→IsPrimal f (g E).α r) ∧
      (∀ F,E⊆F→(g F).α=(g E).α ∧ (g F).β=(g E).β) ∧
      (∀ F,E⊆F→∀ r,
        (PrimalOn f (insert t0 F) (g F).α r∧lawExpect v r=(g F).β)↔
        (IsPrimal f (g E).α r∧lawExpect v r=(g E).β)) := by
  classical
  choose J hJ htest using hrows
  let seq : ℕ→Finset T:=Nat.rec ∅ (fun _ s=>s∪J s)
  have hstep (n : ℕ) : seq n⊆seq (n+1) := by change seq n⊆seq n∪J (seq n); exact Finset.subset_union_left
  have hmono (n m : ℕ) (h : n≤m) : seq n⊆seq m :=
    monotone_nat_of_le_succ hstep h
  have hcard (n : ℕ) : (seq n).card≤n*M := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change (seq n∪J (seq n)).card≤(n+1)*M
      calc
        _≤(seq n).card+(J (seq n)).card:=Finset.card_union_le _ _
        _≤n*M+M:=Nat.add_le_add ih (hJ _)
        _=_:=by ring
  have hstable : ∃ n<Fintype.card C,
      (g (seq (n+1))).α=(g (seq n)).α ∧ (g (seq (n+1))).β=(g (seq n)).β := by
    by_contra! hn
    have hinj : Function.Injective (fun n : Fin (Fintype.card C+1)=>code (seq n.val)) := by
      intro i j he
      by_contra hne
      have hh (a b : Fin (Fintype.card C+1)) (hab : a<b)
          (he : code (seq a.val)=code (seq b.val)) : False := by
        have ha : a.val<Fintype.card C := by have h1:=b.isLt; change a.val<b.val at hab; omega
        have hab' : a.val+1≤b.val := hab
        have h0:=hcode _ _ he
        have hα : (g (seq a.val)).α=(g (seq b.val)).α:=congrArg Prod.fst h0
        have hβ : (g (seq a.val)).β=(g (seq b.val)).β:=congrArg Prod.snd h0
        have h1:=game_values_mono (g (seq a.val)) (g (seq (a.val+1)))
          (Finset.insert_subset_insert t0 (hstep a.val))
        have h2:=game_values_mono (g (seq (a.val+1))) (g (seq b.val))
          (Finset.insert_subset_insert t0 (hmono _ _ hab'))
        have hα1 : (g (seq (a.val+1))).α=(g (seq a.val)).α:=le_antisymm (h2.1.trans_eq hα.symm) h1.1
        have hα2 : (g (seq (a.val+1))).α=(g (seq b.val)).α:=hα1.trans hα
        have hβ1:=h1.2 hα1.symm
        have hβ2:=h2.2 hα2
        have hβ' : (g (seq (a.val+1))).β=(g (seq a.val)).β:=le_antisymm hβ1 (hβ.le.trans hβ2)
        exact hn a.val ha hα1 hβ'
      exact (lt_or_gt_of_ne hne).elim (fun h=>hh i j h he) (fun h=>hh j i h he.symm)
    have h:=Fintype.card_le_of_injective _ hinj
    simp at h
  obtain ⟨n,hn,hα,hβ⟩:=hstable
  let E:=seq (n+1)
  have hsubset : seq n⊆E := hstep n
  have hj : J (seq n)⊆E := by change J (seq n)⊆seq n∪J (seq n); exact Finset.subset_union_right
  have hglobal (r : S→₀ℝ) (hr : PrimalOn f (insert t0 E) (g E).α r)
      (hv : lawExpect v r=(g E).β) : IsPrimal f (g E).α r := by
    change (g (seq (n+1))).α=(g (seq n)).α at hα
    have hα' : (g E).α=(g (seq n)).α:=hα
    have hβ' : (g E).β=(g (seq n)).β:=hβ
    have hr' : PrimalOn f (insert t0 (seq n)) (g (seq n)).α r := by
      rw [←hα']
      exact ⟨hr.1,fun t ht=>hr.2 t (Finset.insert_subset_insert t0 hsubset ht)⟩
    have hh:=htest (seq n) r hr' (hv.trans hβ') (fun t ht=>by
      rw [←hα']
      exact hr.2 t (Finset.mem_insert_of_mem (hj ht)))
    rw [hα']
    exact hh
  have hvalues (F : Finset T) (hEF : E⊆F) : (g F).α=(g E).α ∧ (g F).β=(g E).β := by
    have hpglobal:=hglobal (g E).q (g E).primal (g E).potential
    have hpF : PrimalOn f (insert t0 F) (g E).α (g E).q:=⟨hpglobal.1,fun t _=>hpglobal.2 t⟩
    have hmono:=game_values_mono (g E) (g F) (Finset.insert_subset_insert t0 hEF)
    have ha := le_antisymm (game_weak_duality f (insert t0 F) _ _ (g F).p (g E).q (g F).dual hpF) hmono.1
    refine ⟨ha,le_antisymm (hmono.2 ha.symm) ?_⟩
    rw [←(g E).potential]
    apply (g F).optimal
    rw [ha]
    exact hpF
  refine ⟨E,(hcard (n+1)).trans (Nat.mul_le_mul_right M (by omega)),hglobal,hvalues,?_⟩
  intro F hEF r
  obtain ⟨ha,hb⟩:=hvalues F hEF
  rw [ha,hb]
  constructor
  · rintro ⟨hr,hvr⟩
    exact ⟨hglobal r ⟨hr.1,fun t ht=>hr.2 t (Finset.insert_subset_insert t0 hEF ht)⟩ hvr,hvr⟩
  · rintro ⟨hr,hvr⟩
    exact ⟨⟨hr.1,fun t _=>hr.2 t⟩,hvr⟩

omit [DecidableEq T] in
/-- The witness property is independent of the chosen optimal game law.
Every larger finite test family has the same two values and exactly the
same full set of two-stage optimal distributions. -/
theorem witness_all_supersets {f : T→S→ℝ} {v : S→ℝ} {E F : Finset T}
    (gE : OptimalGame f v E) (gF : OptimalGame f v F) (hEF : E⊆F)
    (hE : ∀ r,PrimalOn f E gE.α r→lawExpect v r=gE.β→IsPrimal f gE.α r) :
    gF.α=gE.α ∧ gF.β=gE.β ∧
      ∀ r,(PrimalOn f F gF.α r∧lawExpect v r=gF.β)↔
        (PrimalOn f E gE.α r∧lawExpect v r=gE.β) := by
  have hglob:=hE gE.q gE.primal gE.potential
  have hqF : PrimalOn f F gE.α gE.q:=⟨hglob.1,fun t _=>hglob.2 t⟩
  have hm:=game_values_mono gE gF hEF
  have ha := le_antisymm (game_weak_duality f F _ _ gF.p gE.q gF.dual hqF) hm.1
  have hb : gF.β=gE.β := le_antisymm (hm.2 ha.symm) (by
    rw [←gE.potential]
    apply gF.optimal
    rw [ha]
    exact hqF)
  refine ⟨ha,hb,fun r=>?_⟩
  rw [ha,hb]
  constructor
  · exact fun h=>⟨⟨h.1.1,fun t ht=>h.1.2 t (hEF ht)⟩,h.2⟩
  · intro h
    have hh:=hE r h.1 h.2
    exact ⟨⟨hh.1,fun t _=>hh.2 t⟩,h.2⟩

omit [DecidableEq T] in
/-- The union of positive optimal supports, and thus any least member
of that actual chain, is unchanged by passing to a larger witness. -/
theorem witness_support_union_stable {f : T→S→ℝ} {v : S→ℝ} {E F : Finset T}
    (gE : OptimalGame f v E) (gF : OptimalGame f v F) (hEF : E⊆F)
    (hE : ∀ r,PrimalOn f E gE.α r→lawExpect v r=gE.β→IsPrimal f gE.α r) :
    {x : S | ∃ r : S→₀ℝ,PrimalOn f E gE.α r∧lawExpect v r=gE.β∧0<r x}=
    {x : S | ∃ r : S→₀ℝ,PrimalOn f F gF.α r∧lawExpect v r=gF.β∧0<r x} := by
  have hh:= (witness_all_supersets gE gF hEF hE).2.2
  ext x
  constructor
  · rintro ⟨r,hpr,hv,hx⟩
    have ht:=(hh r).mpr ⟨hpr,hv⟩
    exact ⟨r,ht.1,ht.2,hx⟩
  · rintro ⟨r,hpr,hv,hx⟩
    have ht:=(hh r).mp ⟨hpr,hv⟩
    exact ⟨r,ht.1,ht.2,hx⟩

end DotExplore.MultiOrbit

end
