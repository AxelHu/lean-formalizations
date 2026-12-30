module
public import CommutingLifts.LieProportionsLeading

/-!
# Independence of all the bracketed columns from PBW independence of ordinary words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces.Tree

open Submodule

variable {C K J : Type} [Ring C] [Field K] [Algebra K C] {n : ℕ}

theorem coordinates {C : Type} [AddCommGroup C] [Module K C] {q : J → C} (h : LinearIndependent K q) (i : J) :
    ∃ f : C →ₗ[K] K, ∀ j, f (q j) = if j = i then 1 else 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination K q)
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(FunLike.evalLinearMap K (J →₀ K) i).comp g,fun j => ?_⟩
  have h' := LinearMap.congr_fun hg (Finsupp.single j 1)
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at h'
  rw [LinearMap.comp_apply, h']
  change (Finsupp.single j (1:K)) i = _
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]

variable {B : Fin n → Type} {z : Tags B → C}

abbrev Decoration (B : Fin n → Type) := Σ c : Neck n, Assign B (canonical c)

def paint (x : Decoration B) := spell (canonical x.1) x.2
def ordered (z : Tags B → C) (x : Decoration B) := expression z (paint x)
def commuted (z : Tags B → C) (x : Decoration B) := brackets z (canonical x.1) x.2
def degrees (x : Decoration B) := (canonical x.1).word

theorem paint_injective : Function.Injective (paint (B := B)) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  change spell (canonical c) i = spell (canonical d) j at h
  have hword := congrArg (List.map Sigma.fst) h
  rw [spell_word,spell_word] at hword
  have e : c = d := distinct hword
  subst d
  rw [spell_injective _ h]

theorem ordered_independent (hp : LinearIndependent K (expression z)) :
    LinearIndependent K (ordered z) := hp.comp paint paint_injective

theorem select (hp : LinearIndependent K (expression z)) (i : Decoration B) :
    ∃ f : C →ₗ[K] K, ∀ j : Decoration B, degrees i ≤ degrees j →
      f (commuted z j) = if j = i then 1 else 0 := by
  obtain ⟨f,hf⟩ := coordinates hp (paint i)
  refine ⟨f, fun j hj => ?_⟩
  have hk : words K z (above (degrees j)) ≤ f.ker := by
    refine span_le.mpr ?_
    rintro x ⟨y,hy,rfl⟩
    change f (expression z y) = 0
    rw [hf,ite_eq_right]
    intro he
    have hgt := hy.2
    rw [he,paint,spell_word] at hgt
    exact hgt.not_ge hj
  have ha := LinearMap.mem_ker.mp (hk (leading K z _ (good j.1) j.2))
  rw [map_sub, sub_eq_zero] at ha
  change f (commuted z j) = f (expression z (paint j)) at ha
  rw [ha,hf]
  by_cases he : j = i
  · rw [he,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (mt (fun h => paint_injective h) he),ite_eq_right he]

theorem bracket_independent [∀ i, Fintype (B i)] (hp : LinearIndependent K (expression z)) :
    LinearIndependent K (commuted z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hne
  let s := univ.filter (fun j => g j ≠ 0)
  obtain ⟨k,hk,hmin⟩ := exists_min_image s degrees ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  obtain ⟨f,hf⟩ := select hp k
  have h := congrArg f hg
  rw [map_sum, map_zero, sum_eq_single_of_mem k (mem_univ _)] at h
  · rw [map_smul,hf k le_rfl,ite_eq_left rfl,smul_eq_mul,mul_one] at h
    exact (mem_filter.mp hk).2 h
  · intro j _ hj
    by_cases hz : g j = 0
    · rw [hz,zero_smul,map_zero]
    · rw [map_smul,hf j (hmin j (mem_filter.mpr ⟨mem_univ _, hz⟩)),
        ite_eq_right hj,smul_zero]

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
