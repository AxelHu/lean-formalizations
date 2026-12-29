import FiniteGeometry
import PositiveWords
import PersistentDirections
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! ### CoverMember -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In an affine pencil in direction x each subspace missing x
    excludes at most one value of the parameter. -/
theorem pencil_finite (x y : V) (W : Submodule ℝ V) (hx : x ∉ W) :
    {t : ℝ | t • x + y ∈ W}.Finite := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  by_contra hn
  apply hx
  have h : (s-t) • x ∈ W := by
    rw [sub_smul]
    simpa only [add_sub_add_right_eq_sub] using
      W.sub_mem (show s • x + y ∈ W from hs) (show t • x + y ∈ W from ht)
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hn)] using W.smul_mem (s-t)⁻¹ h

theorem avoid_union (U : Submodule ℝ V) {F : Set (Submodule ℝ V)} (hF : F.Finite)
    (h : ∀ W ∈ F, ¬U ≤ W) : ∃ x ∈ U, x ∉ covered F := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp [covered]⟩
  | @insert W F _ fin ih =>
    obtain ⟨x,hx,hxf⟩ := ih fun S hs => h S (Set.mem_insert_of_mem W hs)
    have bad := h W (Set.mem_insert W F)
    change ¬ ∀ ⦃y : V⦄, y ∈ U → y ∈ W at bad
    push Not at bad
    obtain ⟨y,hy,hyw⟩ := bad
    have ff : (⋃ S ∈ F, {t : ℝ | t • x + y ∈ S}).Finite :=
      fin.biUnion fun S hs => pencil_finite x y S (fun hn => hxf ⟨S,hs,hn⟩)
    obtain ⟨t,ht⟩ := ff.exists_notMem
    by_cases hn : x ∈ W
    · refine ⟨t • x + y,U.add_mem (U.smul_mem _ hx) hy,?_⟩
      rintro ⟨S,hS,hv⟩
      rcases Set.mem_insert_iff.mp hS with rfl|hs
      · exact hyw (by simpa using S.sub_mem hv (S.smul_mem t hn))
      · exact ht (Set.mem_biUnion hs hv)
    exact ⟨x,hx,fun ⟨S,hs,hv⟩ => (Set.mem_insert_iff.mp hs).elim
      (fun he => hn (he ▸ hv)) (fun h' => hxf ⟨S,h',hv⟩)⟩

theorem covered_by_one (U : Submodule ℝ V) {F : Set (Submodule ℝ V)} (hF : F.Finite)
    (h : (U : Set V) ⊆ covered F) : ∃ W ∈ F, U ≤ W := by
  by_contra! he
  obtain ⟨x,hx,hn⟩ := avoid_union U hF he
  exact hn (h hx)

end Passage
end FlagRecovery.Barrier
end

/-! ### WordImages -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V}

/-- Ordinary irreducibility, expressed without finite arrangements. -/
def SimpleAction (T : I → V →L[ℝ] V) : Prop :=
  ∀ W : Submodule ℝ V, (∀ i x, x ∈ W → T i x ∈ W) → W = ⊥ ∨ W = ⊤

theorem prod_inj (h : ∀ i, Function.Injective (T i)) (w) :
    Function.Injective (prodOp T w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons i w ih => exact ih.comp (h i)

theorem prod_append (T : I → V →L[ℝ] V) (u w : List I) :
    prodOp T (u ++ w) = prodOp T w * prodOp T u := by
  induction u with
  | nil => simp [prodOp]
  | cons i u ih => rw [List.cons_append,prodOp,prodOp,ih,mul_assoc]

/-- Image subspace for a chronological word. -/
def visit (T : I → V →L[ℝ] V) (w : List I) (W : Submodule ℝ V) :=
  W.map (prodOp T w).toLinearMap

theorem mem_visit {w : List I} {x : V} {W : Submodule ℝ V} (hx : x ∈ W) :
    prodOp T w x ∈ visit T w W :=
  ⟨x,hx,rfl⟩

theorem visit_nil (T : I → V →L[ℝ] V) (W : Submodule ℝ V) :
    visit T [] W = W := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem visit_append (T : I → V →L[ℝ] V) (u w : List I) (W : Submodule ℝ V) :
    visit T (u ++ w) W = visit T w (visit T u W) := by
  unfold visit
  rw [prod_append]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

theorem visit_inj (h : ∀ i, Function.Injective (T i)) (w : List I) :
    Function.Injective (visit T w) :=
  Submodule.map_injective_of_injective (f := (prodOp T w).toLinearMap) (prod_inj h w)

def trips (T : I → V →L[ℝ] V) (W : Submodule ℝ V) :=
  Set.range fun w => visit T w W

theorem trip_self (T : I → V →L[ℝ] V) (W : Submodule ℝ V) : W ∈ trips T W :=
  ⟨[], visit_nil T W⟩

theorem visit_stays {U W : Submodule ℝ V} (h : U ∈ trips T W) (w : List I) :
    visit T w U ∈ trips T W := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p++w,visit_append T p w W⟩

theorem span_visits (hs : SimpleAction T) {x : V} (hx : x ≠ 0) :
    Submodule.span ℝ (Set.range (fun w => prodOp T w x)) = ⊤ := by
  let S := Set.range (fun w => prodOp T w x)
  let W := Submodule.span ℝ S
  have stable (i : I) : W ≤ W.comap (T i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply Submodule.mem_comap.mpr
    exact Submodule.subset_span ⟨w ++ [i],by simp only [snoc]; rfl⟩
  rcases hs W (fun i _ hy => stable i hy) with h|h
  · have m : x ∈ W := Submodule.subset_span ⟨[],rfl⟩
    rw [h] at m
    exact (hx m).elim
  exact h

end Passage
end FlagRecovery.Barrier
end

/-! ### FiniteVisits -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

theorem visit_dim (h : ∀ i, Function.Injective (T i))
    (w : List I) (U : Submodule ℝ V) :
    finrank ℝ (visit T w U) = finrank ℝ U :=
  (Submodule.equivMapOfInjective (prodOp T w).toLinearMap (prod_inj h w) U).finrank_eq.symm

theorem visit_nonzero (h : ∀ i, Function.Injective (T i))
    (nz : U ≠ ⊥) (w : List I) : visit T w U ≠ ⊥ := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  intro he
  have l := mem_visit (T := T) (w := w) hx
  rw [he] at l
  exact hn (prod_inj h w (show prodOp T w x = prodOp T w 0 by rw [map_zero];exact l))

/-- All positive images of a finite orbit may be returned by positive words. -/
theorem trip_back (h : ∀ i, Function.Injective (T i))
    (fin : (trips T W).Finite) (hw : U ∈ trips T W) :
    ∃ w, visit T w U = W := by
  have ft : (trips T U).Finite := fin.subset (by
    rintro _ ⟨w,rfl⟩
    exact visit_stays hw w)
  obtain ⟨p,hp⟩ := hw
  let f (X : trips T U) : trips T U := ⟨visit T p X.val,visit_stays X.property p⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (visit_inj h p (congrArg Subtype.val e))
  letI : Finite (trips T U) := ft
  obtain ⟨X,e⟩ := Finite.surjective_of_injective inj ⟨U,trip_self T U⟩
  have hX : visit T p X.val = U := congrArg Subtype.val e
  have eq : X.val = W := visit_inj h p (hX.trans hp.symm)
  exact show W ∈ trips T U from by rw [← eq]; exact X.property

theorem trips_eq (h : ∀ i, Function.Injective (T i))
    (fin : (trips T W).Finite) (hw : U ∈ trips T W) :
    trips T U = trips T W := by
  obtain ⟨w,hw'⟩ := trip_back h fin hw
  have back : W ∈ trips T U := ⟨w,hw'⟩
  exact Set.Subset.antisymm (by rintro _ ⟨p,rfl⟩;exact visit_stays hw p)
    (by rintro _ ⟨p,rfl⟩;exact visit_stays back p)

end Passage
end FlagRecovery.Barrier
end

/-! ### TargetPosition -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Module

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def smallImage (x : V) (a : ℝ) (B : V →L[ℝ] W) : ℝ :=
  if ‖B x‖ ≤ a*‖B‖ then 1 else 0

theorem smallImage_pos (x : V) (a : ℝ) (B : V →L[ℝ] W) : 0 ≤ smallImage x a B := by
  unfold smallImage
  split <;> norm_num

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

open scoped Classical in
theorem thick_in_target (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {m : ℕ} (v : Fin m → V)
    (gen : ∀ U : Submodule ℝ V, U ≠ ⊤ →
      (∑ j, if v j ∈ U then 1 else 0 : ℕ) ≤ finrank ℝ U) :
    ∃ a > 0, ∀ B : V →L[ℝ] W, B ≠ 0 →
        ∑ j, smallImage (v j) a B ≤ (finrank ℝ V:ℝ) := by
  classical
  let A (B : V →L[ℝ] W) (a : ℝ) :=
    (∑ j, if ‖B (v j)‖ ≤ a then 1 else 0 : ℕ) ≤ finrank ℝ V
  have mono (B) {a b : ℝ} (_ : 0 < a) (h : a ≤ b) (hb : A B b) : A B a := by
    refine le_trans (sum_le_sum fun j _ => ?_) hb
    split
    next h' => rw [if_pos (h'.trans h)]
    next => exact Nat.zero_le _
  letI : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _
  have nearby (B : V →L[ℝ] W) (hB : B ∈ Metric.sphere (0 : V →L[ℝ] W) 1) :
      ∃ r > 0, ∀ᶠ C in 𝓝 B, A C r := by
    have nb : B ≠ 0 := norm_pos_iff.mp (by rw [show ‖B‖ = 1 by simpa using hB]; exact one_pos)
    have hk : B.ker ≠ ⊤ := fun e => nb (ContinuousLinearMap.ext fun y =>
      DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) y)
    have sep (j : Fin m) : ∃ r > 0, ∀ᶠ C : V →L[ℝ] W in 𝓝 B,
        ‖C (v j)‖ ≤ r → v j ∈ B.ker := by
      by_cases h : v j ∈ B.ker
      · exact ⟨1, one_pos, Eventually.of_forall fun _ _ => h⟩
      have l := norm_pos_iff.mpr (show B (v j) ≠ 0 from fun e => h (LinearMap.mem_ker.mpr e))
      have ct : Continuous (fun C : V →L[ℝ] W => ‖C (v j)‖) :=
        (ContinuousLinearMap.apply ℝ W (v j)).continuous.norm
      refine ⟨_,half_pos l,?_⟩
      filter_upwards [(ct.tendsto B).eventually (Ioi_mem_nhds (half_lt_self l))] with C hc
      exact fun e => False.elim (hc.not_ge e)
    choose r hr he using sep
    have sm : ∃ a > 0, ∀ j, a ≤ r j := by
      by_cases h : (univ : Finset (Fin m)).Nonempty
      · exact ⟨univ.inf' h r, (lt_inf'_iff _).mpr (fun j _ => hr j),
          fun j => inf'_le r (mem_univ j)⟩
      exact ⟨1,one_pos,fun j => False.elim (h ⟨j,mem_univ _⟩)⟩
    obtain ⟨a,ha,sm⟩ := sm
    refine ⟨a,ha,?_⟩
    filter_upwards [eventually_all.mpr he] with C hC
    refine le_trans (sum_le_sum fun j _ => ?_) ((gen _ hk).trans B.ker.finrank_le)
    split
    next h => rw [if_pos (hC j (h.trans (sm j)))]
    next => exact Nat.zero_le _
  obtain ⟨a,ha,h⟩ := compact_lower (isCompact_sphere (0 : V →L[ℝ] W) 1) A mono nearby
  refine ⟨a,ha,fun B nb => ?_⟩
  have hb := norm_pos_iff.mpr nb
  have k := h (‖B‖⁻¹ • B) (by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'])
  unfold A at k
  simp only [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_comm ‖B‖] at k
  unfold smallImage
  exact_mod_cast k

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem smallImage_stable {a : ℝ} {x y : V} (d : ‖x-y‖ ≤ a/2)
    (B : V →L[ℝ] W) : smallImage y (a/2) B ≤ smallImage x a B := by
  unfold smallImage
  split
  next h =>
    have h1 : ‖B x‖ ≤ ‖B (x-y)‖ + ‖B y‖ := by
      simpa only [map_sub,sub_add_cancel] using norm_add_le (B (x-y)) (B y)
    have h2 : ‖B (x-y)‖ ≤ ‖B‖*(a/2) :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))
    rw [if_pos (show ‖B x‖ ≤ a*‖B‖ by linarith)]
  next => split <;> norm_num

theorem nearby_images (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {I : Type*} {T : I → V →L[ℝ] V} (hs : StrongAction T) {x : V} (hx : x ≠ 0) (m : ℕ) :
    ∃ (w : Fin m → List I) (a : ℝ), 0 < a ∧
    ∀ᶠ y in 𝓝 x, ∀ B : V →L[ℝ] W, B ≠ 0 →
      ∑ j, smallImage (prodOp T (w j) y) a B ≤ (finrank ℝ V:ℝ) := by
  obtain ⟨w,gen⟩ := general_position hs hx m
  obtain ⟨a,ha,ctrl⟩ := thick_in_target W _ gen
  have sep (j : Fin m) :
      ∀ᶠ y in 𝓝 x, ‖prodOp T (w j) x - prodOp T (w j) y‖ < a/2 := by
    let f := prodOp T (w j)
    have ct : Continuous (fun y => ‖f x - f y‖) := (continuous_const.sub f.continuous).norm
    exact (ct.tendsto x).eventually (Iio_mem_nhds (show ‖f x - f x‖ < a/2 by simpa using half_pos ha))
  refine ⟨w,a/2,half_pos ha,?_⟩
  filter_upwards [eventually_all.mpr sep] with y hy
  intro B hb
  exact le_trans (sum_le_sum fun j _ => smallImage_stable (hy j).le B) (ctrl B hb)

end Passage
end FlagRecovery.Barrier
end

/-! ### LeastOrbit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

/-- A subspace of least positive dimension among those with finite orbit. -/
structure LeastOrbit (T : I → V →L[ℝ] V) (W : Submodule ℝ V) : Prop where
  nz : W ≠ ⊥
  finite : (trips T W).Finite
  small : ∀ D : Submodule ℝ V, D ≠ ⊥ → (trips T D).Finite →
    finrank ℝ W ≤ finrank ℝ D

theorem LeastOrbit.member (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (hu : U ∈ trips T W) : LeastOrbit T U := by
  obtain ⟨w,hw⟩ := hu
  subst U
  refine ⟨visit_nonzero inj h.nz w,?_,fun D hn hf => ?_⟩
  · rw [trips_eq inj h.finite (visit_stays (trip_self T W) w)]
    exact h.finite
  · rw [visit_dim inj]
    exact h.small D hn hf

variable [FiniteDimensional ℝ V]

theorem least_orbit [Nontrivial V] (inj : ∀ i, Function.Injective (T i)) :
    ∃ W, LeastOrbit T W := by
  classical
  have top : (trips T ⊤).Finite := by
    refine (Set.finite_singleton (⊤ : Submodule ℝ V)).subset ?_
    rintro _ ⟨w,rfl⟩
    exact Submodule.eq_of_le_of_finrank_le le_top (visit_dim inj w ⊤).ge
  let goal (k : ℕ) := ∃ U : Submodule ℝ V,
    U ≠ ⊥ ∧ (trips T U).Finite ∧ finrank ℝ U = k
  have ex : ∃ k, goal k := ⟨_,⊤,top_ne_bot,top,rfl⟩
  obtain ⟨W,hn,hf,hd⟩ := Nat.find_spec ex
  exact ⟨W,hn,hf,fun D h df => hd.le.trans (Nat.find_min' ex ⟨D,h,df,rfl⟩)⟩

omit [FiniteDimensional ℝ V] in
/-- Finite orbit for all loops gives finite orbit for all words. -/
theorem finite_of_loops (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) {D : Submodule ℝ V}
    {F : Set (Submodule ℝ V)} (fin : F.Finite)
    (loop : ∀ w, visit T w W = W → visit T w D ∈ F) :
    (trips T D).Finite := by
  classical
  choose r hr using fun U : trips T W => trip_back inj h.finite U.property
  letI : Finite (trips T W) := h.finite
  let H (U : trips T W) := visit T (r U) ⁻¹' F
  have fH (U) : (H U).Finite := fin.preimage (visit_inj inj (r U)).injOn
  refine (Set.finite_iUnion fH).subset ?_
  rintro _ ⟨w,rfl⟩
  let U : trips T W := ⟨visit T w W, ⟨w,rfl⟩⟩
  refine Set.mem_iUnion.mpr ⟨U,?_⟩
  change visit T (r U) (visit T w D) ∈ F
  rw [← visit_append]
  exact loop _ ((visit_append _ _ _ _).trans (hr U))

end Passage
end FlagRecovery.Barrier
end

/-! ### LoopAction -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

abbrev RoundTrip (T : I → V →L[ℝ] V) (W : Submodule ℝ V) :=
  {w : List I // visit T w W = W}

theorem returned (w : RoundTrip T W) (x : W) : prodOp T w.val x ∈ W := by
  have k := mem_visit (T := T) (w := w.val) x.property
  rw [w.property] at k
  exact k

def loopAct (T : I → V →L[ℝ] V) (W : Submodule ℝ V)
    (w : RoundTrip T W) : W →L[ℝ] W :=
  ((prodOp T w.val).comp W.subtypeL).codRestrict W (returned w)

theorem loop_inj (inj : ∀ i, Function.Injective (T i)) (w : RoundTrip T W) :
    Function.Injective (loopAct T W w) := by
  intro x y e
  exact Subtype.ext (prod_inj inj w.val (congrArg Subtype.val e))

theorem loop_image (w : RoundTrip T W) (D : Submodule ℝ W) :
    visit T w.val (D.map W.subtype) =
      (D.map (loopAct T W w).toLinearMap).map W.subtype := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

theorem loop_word (L : List (RoundTrip T W)) :
    ∃ w : RoundTrip T W, ∀ x : W, prodOp T w.val x = (prodOp (loopAct T W) L x : W).val := by
  induction L with
  | nil => exact ⟨⟨[],visit_nil _ _⟩,fun x => rfl⟩
  | cons u L ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨⟨u.val ++ w.val,by rw [visit_append,u.property,w.property]⟩,fun x => ?_⟩
    change prodOp T (u.val ++ w.val) _ = _
    rw [prod_append]
    exact hw (loopAct T W u x)

variable [FiniteDimensional ℝ V]

/-- A finite union preserved by the loops would give a still smaller
    positive-dimensional subspace with finite orbit. -/
theorem LeastOrbit.strong (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) : StrongAction (loopAct T W) := by
  intro F fin proper stable x hx
  by_contra hn
  obtain ⟨S,hS,hx⟩ := hx
  obtain ⟨D,hd,high⟩ := Set.exists_max_image F (fun D => finrank ℝ D) fin ⟨S,hS⟩
  have sp : S ≠ ⊥ := fun e => hn (e ▸ hx : x ∈ (⊥ : Submodule ℝ W))
  have dp := (finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr sp)).trans_le
    (high S hS)
  have dd : finrank ℝ (D.map W.subtype) = finrank ℝ D :=
    (Submodule.equivMapOfInjective _ W.subtype_injective D).finrank_eq.symm
  have nz : D.map W.subtype ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (finrank_pos_iff.mp (dp.trans_eq dd.symm))
  have finite : (trips T (D.map W.subtype)).Finite := by
    refine finite_of_loops h inj (fin.image (fun Y => Y.map W.subtype)) ?_
    intro w hw
    let u : RoundTrip T W := ⟨w,hw⟩
    rw [show visit T w (D.map W.subtype) = _ from loop_image u D]
    let A := D.map (loopAct T W u).toLinearMap
    have sub : (A : Set W) ⊆ covered F := by
      rintro _ ⟨y,hy,rfl⟩
      exact stable u ⟨D,hd,hy⟩
    obtain ⟨B,hb,le⟩ := covered_by_one A fin sub
    have same : finrank ℝ A = finrank ℝ D :=
      (Submodule.equivMapOfInjective _ (loop_inj inj u) D).finrank_eq.symm
    have e : A = B := Submodule.eq_of_le_of_finrank_le le ((high B hb).trans_eq same.symm)
    exact Set.mem_image_of_mem _ (show A ∈ F from e.symm ▸ hb)
  have tiny : finrank ℝ W ≤ finrank ℝ D := (h.small _ nz finite).trans_eq dd
  exact proper D hd (Submodule.eq_of_le_of_finrank_le le_top
    ((⊤ : Submodule ℝ W).finrank_le.trans tiny))

end Passage
end FlagRecovery.Barrier
end

/-! ### RatioChain -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

abbrev pairs (p : Law I) (T : I → V →L[ℝ] V) :=
  p.run (fun i (z : V × V) => (T i z.1, T i z.2))

def ratioLive (p : Law I) (T : I → V →L[ℝ] V) (x y : V) (a : ℝ) (n : ℕ) :=
  (pairs p T).live (fun z => ‖z.1‖ - a*‖z.2‖) n (x,y)

theorem ratio_mono (p : Law I) (T : I → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (x y : V) : ratioLive p T x y b n ≤ ratioLive p T x y a n :=
  live_mono _ (fun z h => sub_pos.mpr ((mul_le_mul_of_nonneg_right hab
    (norm_nonneg z.2)).trans_lt (sub_pos.mp h))) n (x,y)

theorem ratio_product (p : Law I) (T : I → V →L[ℝ] V)
    (x y : V) (l : ℝ) (n : ℕ) (B : V →L[ℝ] V) :
    (opChain p T).live (fun A => ‖A x‖ - l*‖A y‖) n B =
      ratioLive p T (B x) (B y) l n := by
  unfold ratioLive
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    simp only [Chain.live]
    split
    · apply sum_congr rfl
      intro i _
      exact congrArg (p.p i * ·) (ih (T i * B))
    · rfl

/-- Pay for a positive prefix. Its intermediate losses are uniformly
    bounded in a neighborhood of the given starting pair. -/
theorem ratio_prefix (p : Law I) (inj : ∀ i, Function.Injective (T i))
    {x y : V} (hx : x ≠ 0) {u : ℝ} (hu : 0 < u) (w : List I) :
    ∃ r > 0, ∀ᶠ z : V × V in 𝓝 (x,y), ∀ n : ℕ,
      p.weight w * ratioLive p T (prodOp T w z.1) (prodOp T w z.2) u n ≤
        ratioLive p T z.1 z.2 r n := by
  induction w generalizing x y with
  | nil => exact ⟨u,hu,Eventually.of_forall fun _ _ => (one_mul _).le⟩
  | cons i w ih =>
    have ne : T i x ≠ 0 := fun h => hx (inj i (h.trans (map_zero _).symm))
    obtain ⟨r,hr,h⟩ := ih (y := T i y) ne
    let a := ‖x‖ / (‖y‖+1)
    have ha := norm_pos_iff.mpr hx
    have pa : 0 < a := by unfold a; positivity
    have bound : a*‖y‖ < ‖x‖ := by
      have k := mul_lt_mul_of_pos_left (lt_add_one ‖y‖) pa
      rw [show a*(‖y‖+1) = ‖x‖ by exact div_mul_cancel₀ _ (by positivity)] at k
      exact k
    have ct : Continuous (fun z : V × V => (T i z.1,T i z.2)) := by fun_prop
    have d : Continuous (fun z : V × V => ‖z.1‖ - a*‖z.2‖) := by fun_prop
    refine ⟨_,lt_min hr pa,?_⟩
    filter_upwards [(ct.tendsto (x,y)).eventually h,
      (d.tendsto (x,y)).eventually (Ioi_mem_nhds (sub_pos.mpr bound))] with z hz hz'
    intro n
    rw [Law.weight,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hz n) (p.pos i).le).trans ?_
    refine (mul_le_mul_of_nonneg_left (ratio_mono p T (min_le_left r a) _ _ _) (p.pos i).le).trans ?_
    exact follow_one (pairs p T) (H := fun z => ‖z.1‖ - min r a * ‖z.2‖) n z
      (sub_pos.mpr ((mul_le_mul_of_nonneg_right (min_le_right r a) (norm_nonneg z.2)).trans_lt
        (sub_pos.mp hz'))) i

end Passage
end FlagRecovery.Barrier
end

/-! ### VectorBridge -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

omit [Fintype I] [FiniteDimensional ℝ V] in
theorem align_word (hs : SimpleAction T) {x : V} {C : V →L[ℝ] V}
    (hx : x ≠ 0) (hc : C ≠ 0) : ∃ w : List I, C (prodOp T w x) ≠ 0 := by
  by_contra! he
  have le : Submodule.span ℝ (Set.range (fun w => prodOp T w x)) ≤ C.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (he w)
  rw [span_visits hs hx] at le
  exact hc (ContinuousLinearMap.ext fun y => LinearMap.mem_ker.mp (le Submodule.mem_top))

/-- Insert a word aligning a given vector with a given nonzero operator.
    This uses ordinary irreducibility even for a permuted family of axes. -/
theorem unit_align (p : Law I) (hs : SimpleAction T) :
    ∃ m : ℕ, 0 < m ∧ ∀ (B : V) (C : V →L[ℝ] V), ‖B‖ = 1 → ‖C‖ = 1 →
      ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
        ‖prodOp T w‖ < (m:ℝ)*‖C (prodOp T w B)‖ := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ _
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  let K := Metric.sphere (0 : V →L[ℝ] V) 1
  have hc : IsCompact K := isCompact_sphere _ _
  let A := fun q : V × (V →L[ℝ] V) => fun n : ℕ =>
    ∃ w : List I, w.length ≤ n ∧ 1 ≤ (n:ℝ)*p.weight w ∧
      ‖prodOp T w‖ < (n:ℝ)*‖q.2 (prodOp T w q.1)‖
  have mono (q) {a b : ℕ} (hab : a ≤ b) (h : A q a) : A q b := by
    obtain ⟨w,hw,hp,h⟩ := h
    have l : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact ⟨w,hw.trans hab,hp.trans (mul_le_mul_of_nonneg_right l (p.weight_pos w).le),
      h.trans_le (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  have near (q) (hq : q ∈ Metric.sphere (0:V) 1 ×ˢ K) : ∃ n, ∀ᶠ y in 𝓝 q, A y n := by
    have pos (B : V →L[ℝ] V) (hb : B ∈ K) : B ≠ 0 :=
      norm_pos_iff.mp (by rw [show ‖B‖ = 1 by simpa [K, Metric.mem_sphere] using hb]; exact one_pos)
    obtain ⟨w,hw⟩ := align_word hs (norm_pos_iff.mp (show 0 < ‖q.1‖ by rw [show ‖q.1‖ = 1 by simpa using hq.1]; exact one_pos)) (pos _ hq.2)
    obtain ⟨n,hn⟩ := exists_nat_gt (max (w.length:ℝ) (max (1 / p.weight w)
      (‖prodOp T w‖ / ‖q.2 (prodOp T w q.1)‖)))
    obtain ⟨len,rest⟩ := max_lt_iff.mp hn
    obtain ⟨pr,large⟩ := max_lt_iff.mp rest
    have b := (div_lt_iff₀ (norm_pos_iff.mpr hw)).mp large
    have cont : Continuous (fun y : V × (V →L[ℝ] V) =>
        (n:ℝ)*‖y.2 (prodOp T w y.1)‖) :=
      continuous_const.mul (continuous_snd.clm_apply
        ((prodOp T w).continuous.comp continuous_fst)).norm
    refine ⟨n,?_⟩
    filter_upwards [(cont.tendsto q).eventually (Ioi_mem_nhds b)] with y hy
    exact ⟨w,by exact_mod_cast len.le,((div_lt_iff₀ (p.weight_pos w)).mp pr).le,hy⟩
  obtain ⟨n,h⟩ := compact_index ((isCompact_sphere (0:V) 1).prod hc) A mono near
  refine ⟨n+1,Nat.succ_pos n,fun B C hb hc' => mono (B,C) (Nat.le_succ n) (h _ ?_)⟩
  simp [K, hb, hc']

def Aligns (p : Law I) (T : I → V →L[ℝ] V) (m : ℕ) : Prop :=
  0 < m ∧ ∀ (B : V) (C : V →L[ℝ] V), B ≠ 0 → C ≠ 0 →
    ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
      ‖prodOp T w‖*‖C‖*‖B‖ ≤ (m:ℝ)*‖C (prodOp T w B)‖

theorem aligns (p : Law I) (hs : SimpleAction T) : ∃ m, Aligns p T m := by
  obtain ⟨m,hm,h⟩ := unit_align p hs
  refine ⟨m,hm,fun B C hb hc => ?_⟩
  have xb := norm_pos_iff.mpr hb
  have xc := norm_pos_iff.mpr hc
  obtain ⟨w,len,pr,k⟩ := h (‖B‖⁻¹ • B) (‖C‖⁻¹ • C)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xb),inv_mul_cancel₀ xb.ne'])
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xc),inv_mul_cancel₀ xc.ne'])
  refine ⟨w,len,pr,?_⟩
  rw [ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xc),
    abs_of_pos (inv_pos.mpr xb)] at k
  apply le_of_lt
  calc
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right k xc) xb
    _ = _ := by field_simp

end Passage
end FlagRecovery.Barrier
end
