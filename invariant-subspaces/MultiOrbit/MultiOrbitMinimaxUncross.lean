module
public import MultiOrbit.MultiOrbitMinimaxHeight
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

open scoped BigOperators
namespace DotExplore.MultiOrbit

variable {S T : Type*}
noncomputable def lawExpect (a : S→ℝ) (p : S→₀ℝ) : ℝ :=
  Finsupp.linearCombination ℝ a p

def IsLaw (p : S→₀ℝ) : Prop := (∀ x,0≤p x) ∧ lawExpect (fun _=>1) p=1

def IsPrimal (f : T→S→ℝ) (α : ℝ) (p : S→₀ℝ) : Prop :=
  IsLaw p ∧ ∀ t,lawExpect (f t) p≤α

theorem lawExpect_add (a : S→ℝ) (p q : S→₀ℝ) :
    lawExpect a (p+q)=lawExpect a p+lawExpect a q := by unfold lawExpect; exact map_add _ _ _
theorem lawExpect_sub (a : S→ℝ) (p q : S→₀ℝ) :
    lawExpect a (p-q)=lawExpect a p-lawExpect a q := by unfold lawExpect; exact map_sub _ _ _
theorem lawExpect_smul (a : S→ℝ) (p : S→₀ℝ) (c : ℝ) :
    lawExpect a (c•p)=c*lawExpect a p := by unfold lawExpect; exact map_smul _ _ _
theorem lawExpect_single (a : S→ℝ) (x : S) (c : ℝ) :
    lawExpect a (Finsupp.single x c)=c*a x := by unfold lawExpect; exact Finsupp.linearCombination_single _ _ _

/-- Maximize an uncrossing-strict potential over minimax-feasible finite
probability laws. Every maximizer has totally ordered positive support. -/
theorem optimal_support_chain [Lattice S] (f : T→S→ℝ) (v : S→ℝ) (α β : ℝ)
    (hsub : ∀ t a b,f t (a⊓b)+f t (a⊔b)≤f t a+f t b)
    (hstrict : ∀ a b,¬a≤b→¬b≤a→v a+v b<v (a⊓b)+v (a⊔b))
    (hmax : ∀ p,IsPrimal f α p→lawExpect v p≤β)
    (p : S→₀ℝ) (hp : IsPrimal f α p) (hv : lawExpect v p=β)
    (a b : S) (ha : 0<p a) (hb : 0<p b) : a≤b ∨ b≤a := by
  classical
  by_contra hn
  rw [not_or] at hn
  have hne : a≠b := fun h=>hn.1 h.le
  let δ:=min (p a) (p b)
  have hδ : 0<δ := lt_min ha hb
  let q:=p-Finsupp.single a δ-Finsupp.single b δ+
    Finsupp.single (a⊓b) δ+Finsupp.single (a⊔b) δ
  have hqexp (w : S→ℝ) : lawExpect w q=lawExpect w p+
      δ*(w (a⊓b)+w (a⊔b)-w a-w b) := by
    unfold q
    simp only [lawExpect_add,lawExpect_sub,lawExpect_single]
    ring
  have hqnn (x : S) : 0≤q x := by
    have hN:=hp.1.1 x
    have h1 : 0≤Finsupp.single (a⊓b) δ x := by
      simp only [Finsupp.single_apply]; split <;> linarith
    have h2 : 0≤Finsupp.single (a⊔b) δ x := by
      simp only [Finsupp.single_apply]; split <;> linarith
    have hh : 0≤p x-Finsupp.single a δ x-Finsupp.single b δ x := by
      by_cases hxa : x=a
      · subst x
        simp [hne,δ]
      · by_cases hxb : x=b
        · subst x
          simp [hne.symm,δ]
        · simpa [Ne.symm hxa,Ne.symm hxb] using hN
    change 0≤(p-Finsupp.single a δ-Finsupp.single b δ+
      Finsupp.single (a⊓b) δ+Finsupp.single (a⊔b) δ) x
    simp only [add_apply,sub_apply]
    linarith
  have hqmass : lawExpect (fun _=>1) q=1 := by
    rw [hqexp, hp.1.2]
    ring
  have hqpr : IsPrimal f α q := by
    refine ⟨⟨hqnn,hqmass⟩,fun t=>?_⟩
    rw [hqexp]
    have h:=hp.2 t
    have hc := hsub t a b
    have hm := mul_nonpos_of_nonneg_of_nonpos hδ.le
      (show f t (a⊓b)+f t (a⊔b)-f t a-f t b≤0 by linarith)
    linarith
  have hh:=hmax q hqpr
  rw [hqexp,hv] at hh
  have hs:=hstrict a b hn.1 hn.2
  have hp':=mul_pos hδ (show 0<v (a⊓b)+v (a⊔b)-v a-v b by linarith)
  linarith

/-- The positive supports of ALL potential-maximizing laws lie in one
chain, by averaging two such laws. -/
theorem optimal_supports_comparable [Lattice S] (f : T→S→ℝ) (v : S→ℝ) (α β : ℝ)
    (hsub : ∀ t a b,f t (a⊓b)+f t (a⊔b)≤f t a+f t b)
    (hstrict : ∀ a b,¬a≤b→¬b≤a→v a+v b<v (a⊓b)+v (a⊔b))
    (hmax : ∀ p,IsPrimal f α p→lawExpect v p≤β)
    (p q : S→₀ℝ) (hp : IsPrimal f α p) (hq : IsPrimal f α q)
    (hvp : lawExpect v p=β) (hvq : lawExpect v q=β)
    (a b : S) (ha : 0<p a) (hb : 0<q b) : a≤b ∨ b≤a := by
  let r:=(1/2:ℝ)•(p+q)
  have he (w : S→ℝ) : lawExpect w r=(lawExpect w p+lawExpect w q)/2 := by
    unfold r
    rw [lawExpect_smul,lawExpect_add]
    ring
  have hr : IsPrimal f α r := by
    refine ⟨⟨fun x=>?_,?_⟩,fun t=>?_⟩
    · change 0≤((1/2:ℝ)•(p+q)) x
      simp only [smul_apply,add_apply,smul_eq_mul]
      positivity [hp.1.1 x,hq.1.1 x]
    · rw [he,hp.1.2,hq.1.2]
      norm_num
    · rw [he]
      linarith [hp.2 t,hq.2 t]
  have hrp : lawExpect v r=β := by rw [he,hvp,hvq]; ring
  have hap : 0<r a := by
    change 0<((1/2:ℝ)•(p+q)) a
    simp only [smul_apply,add_apply,smul_eq_mul]
    positivity [hq.1.1 a]
  have hbp : 0<r b := by
    change 0<((1/2:ℝ)•(p+q)) b
    simp only [smul_apply,add_apply,smul_eq_mul]
    positivity [hp.1.1 b]
  exact optimal_support_chain f v α β hsub hstrict hmax r hr hrp a b hap hbp

end DotExplore.MultiOrbit

end
