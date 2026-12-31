import OptimalCuts
import Mathlib.Data.Finset.Sort

/-! ### ProfileSlots -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Sort a finite set of heights in the available dimension. Padding
is permitted because the final tilt is performed in the strict model. -/

variable {d i : ℕ} {p : Fin d → ℝ} {S : Finset ℝ} {x y : Fin d}
variable {u δ : ℝ}

theorem sorted_heights (hs : S.Nonempty) (hd : S.card ≤ d) :
    ∃ p : Fin d → ℝ, Monotone p ∧ Set.range p = (S : Set ℝ) := by
  have hn := Finset.card_pos.mpr hs
  let f : Fin d → Fin S.card := fun a =>
    ⟨min a.val (S.card-1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hf : Monotone f := by
    intro a b h
    exact min_le_min_right _ (show a.val ≤ b.val from h)
  let e := S.orderEmbOfFin rfl
  refine ⟨e ∘ f, e.monotone.comp hf, ?_⟩
  rw [Set.range_eq_iff]
  refine ⟨fun a => Finset.orderEmbOfFin_mem _ _ _, ?_⟩
  intro b hb
  rw [← S.range_orderEmbOfFin rfl] at hb
  obtain ⟨a, rfl⟩ := hb
  let z : Fin d := ⟨a.val, lt_of_lt_of_le a.isLt hd⟩
  have he : f z = a := Fin.ext (min_eq_left (show a.val ≤ S.card-1 by omega))
  exact ⟨z, congrArg e he⟩

theorem adjacent_slots (hm : Monotone p) (hz : 0 ∈ Set.range p)
    (hp : u ∈ Set.range p) (hu : 0 < u) (hn : NextValue (Set.range p) 0 u) :
    ∃ x y : Fin d, x.val+1 = y.val ∧ p x = 0 ∧ p y = u := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨b, hb⟩ := hp
  let T := Finset.univ.filter (fun a : Fin d => p a = 0)
  have ht : T.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  let x := T.max' ht
  have hx : p x = 0 := (Finset.mem_filter.mp (Finset.max'_mem T ht)).2
  have hxb : x.val < b.val := hm.reflect_lt (by linarith : p x < p b)
  let y : Fin d := ⟨x.val+1, by omega⟩
  have hxy : x.val+1 = y.val := rfl
  refine ⟨x, y, hxy, hx, ?_⟩
  have hy : x < y := by change x.val < y.val; omega
  have hyb := hm (show y ≤ b by change y.val ≤ b.val; omega)
  rcases hn _ (Set.mem_range_self y) with h | h
  · have ht' : y ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by linarith [hm hy.le]⟩
    exact False.elim (not_le.mpr hy (Finset.le_max' T _ ht'))
  linarith

theorem choose_slots (hr : Set.range p = (S : Set ℝ))
    (hx : p x = 0) (hy : p y = u) (hu : 0 < u) :
    ∃ f : ℝ → Fin d, f 0 = x ∧ f u = y ∧ ∀ a ∈ S, p (f a) = a := by
  have hs : ∀ a : ℝ, ∃ z, a ∈ S → p z = a := by
    intro a
    by_cases h : a ∈ S
    · have h' : a ∈ Set.range p := by rwa [hr]
      exact ⟨h'.choose, fun _ => h'.choose_spec⟩
    exact ⟨x, fun he => False.elim (h he)⟩
  choose g hg using hs
  refine ⟨fun a => if a = 0 then x else if a = u then y else g a, by simp,
    by simp [hu.ne'], ?_⟩
  intro a ha
  dsimp only
  split_ifs with h h
  · exact hx.trans h.symm
  · exact hy.trans h.symm
  exact hg a ha

def byLength (p : Fin d → ℝ) : Family :=
  fun a b => ∃ (x y : Fin d), x.val = a ∧ y.val = b ∧ p y - p x < 1

theorem byLength_iff : byLength p x.val y.val ↔ p y - p x < 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    rwa [← Fin.ext ha, ← Fin.ext hb]
  exact fun h => ⟨x, y, rfl, rfl, h⟩

theorem byLength_ideal (hm : Monotone p) : Ideal d (byLength p) := by
  rintro _ _ k h h₁ h₂ h₃ h₄ ⟨a, b, rfl, rfl, he⟩
  exact ⟨⟨k, by omega⟩, ⟨h, by omega⟩, rfl, rfl,
    by linarith [hm (show a ≤ ⟨k, by omega⟩ from h₁), hm (show (⟨h, by omega⟩ : Fin d) ≤ b from h₃)]⟩

theorem byLength_cut (hs : Spread δ (Set.range p)) : FlagCut (byLength p) p δ := by
  intro a b _
  rw [byLength_iff]
  rcases hs _ (Set.mem_range_self a) _ (Set.mem_range_self b) with h | h
  · exact ⟨fun _ => h, le_of_not_gt⟩
  exact ⟨fun hh => False.elim (not_lt_of_ge h hh), fun _ => h⟩

end GapProfile
end

/-! ### ProfileLinks -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! All larger margins must respect every saturated step at the
original margin. No formula for the perturbed shortest path is needed. -/

def Respects (δ : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, y-x = 1-δ ∨ y-x = -1 → f y - f x ≤ y-x

structure Link (δ : ℝ) (S : Finset ℝ) (x y : ℝ) : Prop where
  start : x ∈ S
  stop : y ∈ S
  pay : ∀ f, Respects δ S f → f y - f x ≤ y-x

structure Witness (d : ℕ) (δ : ℝ) (S : Finset ℝ) (u z : ℝ) : Prop where
  count : S.card ≤ d
  spread : Spread δ (S : Set ℝ)
  next : NextValue (S : Set ℝ) 0 u
  least : ∀ a ∈ S, z ≤ a
  up : Link δ S 0 u
  down : Link δ S 0 z
  width : δ ≤ u
  matchPrice : δ*(-z) = (1-δ)*u

variable {d i : ℕ} {δ u z x y v t A : ℝ} {S T : Finset ℝ}

theorem Link.same (hx : x ∈ S) : Link δ S x x :=
  ⟨hx, hx, fun _ _ => by simp⟩

theorem Link.edge (hx : x ∈ S) (hy : y ∈ S) (he : y-x = 1-δ ∨ y-x = -1) :
    Link δ S x y := ⟨hx, hy, fun _ h => h x hx y hy he⟩

theorem Link.more (h : Link δ S x y) (hs : S ⊆ T) : Link δ T x y :=
  ⟨hs h.start, hs h.stop,
    fun f hf => h.pay f (fun a ha b hb => hf a (hs ha) b (hs hb))⟩

theorem Link.join (h : Link δ S x y) (g : Link δ S y v) : Link δ S x v :=
  ⟨h.start, g.stop, fun f hf => by linarith [h.pay f hf, g.pay f hf]⟩

theorem compare_steps {p q : Fin d → ℝ} {f : ℝ → Fin d}
    (hp : 0 < δ) (hu : δ < 1) (ht : δ ≤ t)
    (hm : Monotone p) (hf : ∀ a ∈ S, p (f a) = a)
    (hc : FlagCut (byLength p) q t) : Respects δ S (q ∘ f) := by
  intro a ha b hb he
  have h₁ := hf a ha
  have h₂ := hf b hb
  simp only [Function.comp_apply]
  rcases he with he | he
  · have h := hm.reflect_lt (by linarith : p (f a) < p (f b))
    have h' := (hc h).1 (by rw [byLength_iff]; linarith)
    linarith
  have h := hm.reflect_lt (by linarith : p (f b) < p (f a))
  have h' := (hc h).2 (by rw [byLength_iff]; linarith)
  linarith

theorem Witness.upper (h : Witness d δ S u z) (hp : 0 < δ) (hu : δ < 1)
    {p q : Fin d → ℝ} {a b : Fin d} (hm : Monotone p) (hr : Set.range p = ↑S)
    (ha : p a = 0) (hb : p b = u) (hi : a.val+1 = b.val)
    (ht : t < 1) (hl : Layout b.val (byLength p) q A t) : t ≤ δ := by
  by_contra! hn
  have hv := hp.trans_le h.width
  obtain ⟨f, hf, hg, he⟩ := choose_slots hr ha hb hv
  have hc := compare_steps hp hu hn.le hm he hl.flag
  have h₁ := h.up.pay _ hc
  have h₂ := h.down.pay _ hc
  simp only [Function.comp_apply, hf, hg, sub_zero] at h₁ h₂
  have hbnd := (inside_bound hl (x := a) (y := b) (by omega) le_rfl ht.le).2
  have hz := h.least 0 h.up.start
  have h₃ : -z ≤ q a := by linarith [hl.nn (f z)]
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.le),
    mul_le_mul_of_nonneg_left h₃ (hp.trans hn).le, h.matchPrice,
    mul_pos (sub_pos.mpr hn) hv, mul_nonneg (sub_nonneg.mpr hn.le) (neg_nonneg.mpr hz)]

end GapProfile
end

/-! ### ProfileRealize -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A witness gives an actual cut. The supremum remains over genuine
positive, simple spectra. The empty exterior and d = 2 are elementary. -/

def Occurs (d : ℕ) (δ : ℝ) : Prop :=
  ∃ i ≤ d, ∃ J, Ideal d J ∧ bestGap d i J = δ

variable {d i : ℕ} {J : Family} {δ u z : ℝ} {S : Finset ℝ}

theorem lower_layout (hd : 2 ≤ d) (hJ : Ideal d J) (hu : δ ≤ 1)
    {p : Fin d → ℝ} {A : ℝ} (hl : Layout i J p A δ) : δ ≤ bestGap d i J := by
  by_contra! ht
  obtain ⟨t, h₁, h₂⟩ := exists_between ht
  have h₃ := (less_best (zero_item hd hJ i)).trans h₁.le
  exact not_le_of_gt h₁ (less_best (from_layout hd h₃ h₂ (h₂.trans_le hu) hl))

theorem Witness.realize (h : Witness d δ S u z) (hd : 2 ≤ d) (hp : 0 < δ) (hu : δ < 1) :
    Occurs d δ := by
  obtain ⟨p, hm, hr⟩ := sorted_heights ⟨0, h.up.start⟩ h.count
  obtain ⟨x, y, he, hx, hy⟩ := adjacent_slots hm
    (by rw [hr]; exact h.up.start) (u := u) (by rw [hr]; exact h.up.stop)
    (hp.trans_le h.width) (by rw [hr]; exact h.next)
  have hi := byLength_ideal hm
  refine ⟨y.val, y.isLt.le, byLength p, hi, le_antisymm ?_ ?_⟩
  · apply csSup_le ⟨0, zero_item hd hi y.val⟩
    intro t ht
    obtain ⟨_, _, hl⟩ := to_layout ht
    exact h.upper hp hu hm hr hx hy he ht.2.1 hl
  let o : Fin d := ⟨0, by omega⟩
  have ho : z ≤ p o := h.least _ (by
    change p o ∈ (S : Set ℝ)
    rw [← hr]
    exact Set.mem_range_self _)
  have hc : FlagCut (byLength p) p δ :=
    byLength_cut (by rw [hr]; exact h.spread)
  have hin : Interior y.val o x y := ⟨rfl, he, rfl⟩
  obtain ⟨_, _, hl⟩ := arrange_inside hin hm hc (by linarith [h.width])
    (by rw [hx, hy, sub_zero]; linarith [h.matchPrice, mul_le_mul_of_nonneg_left ho hp.le])
  exact lower_layout hd hi hu.le hl

theorem full_occurs (hd : 2 ≤ d) : Occurs d 1 := by
  let J : Family := fun _ _ => True
  have hJ : Ideal d J := fun {_ _ _ _} _ _ _ _ _ => trivial
  have hl : Layout d J (fun _ : Fin d => 0) 0 1 := by
    refine ⟨monotone_const, fun _ => le_rfl, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · intro a
      simp [a.isLt, not_le.mpr a.isLt]
    intro _ _ _
    simp [J]
  exact ⟨d, le_rfl, J, hJ, le_antisymm (best_bounds hd hJ d).2
    (lower_layout hd hJ le_rfl hl)⟩

theorem corner_occurs (hd : 2 ≤ d) : Occurs d (gap d) := by
  have hJ := corner_ideal d
  refine ⟨d-1, by omega, corner d, hJ, le_antisymm ?_ (best_bounds hd hJ _).1⟩
  apply csSup_le ⟨0, zero_item hd hJ _⟩
  rintro t ⟨_, _, s, A, B, ha, hb, hs⟩
  unfold Spectrum.cost at hs
  obtain ⟨hp, hf⟩ := (charges_iff _ _).mp hs
  exact mixed_limit hd (fun a => (s.pos a).le) s.inc.monotone ha hb hp hf

end GapProfile
end

/-! ### ProfileTrail -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A trail of n steps occupies at most n+1 positions. At a fork
the common initial segment only has to be paid for once. -/

def Trail (δ : ℝ) (P : ℝ → Prop) (n : ℕ) (x y : ℝ) : Prop :=
  ∃ S : Finset ℝ, S.card ≤ n+1 ∧ Link δ S x y ∧ ∀ a ∈ S, P a

variable {δ x y z u a : ℝ} {P : ℝ → Prop} {m n k : ℕ}
variable {S T : Finset ℝ}

theorem union_count (hs : S.card ≤ m+1) (ht : T.card ≤ n+1)
    (ha : a ∈ S) (hb : a ∈ T) : (S ∪ T).card ≤ m+n+1 := by
  have hh := Finset.card_union_add_card_inter S T
  have hp : 0 < (S ∩ T).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  omega

theorem Trail.still (hx : P x) : Trail δ P 0 x x :=
  ⟨{x}, by simp, Link.same (by simp), by simpa using hx⟩

theorem Trail.edge (hx : P x) (hy : P y) (he : y-x = 1-δ ∨ y-x = -1) :
    Trail δ P 1 x y := by
  refine ⟨{x, y}, ?_, Link.edge (by simp) (by simp) he, ?_⟩
  · simpa using Finset.card_insert_le x ({y} : Finset ℝ)
  simp [hx, hy]

theorem Trail.join (h : Trail δ P m x y) (g : Trail δ P n y z) :
    Trail δ P (m+n) x z := by
  obtain ⟨S, hs, hu, hS⟩ := h
  obtain ⟨T, ht, hv, hT⟩ := g
  refine ⟨S ∪ T, union_count hs ht hu.stop hv.start,
    (hu.more Finset.subset_union_left).join (hv.more Finset.subset_union_right), ?_⟩
  exact fun a ha => (Finset.mem_union.mp ha).elim (hS a) (hT a)

theorem Trail.fork (h : Trail δ P m x y) (g : Trail δ P n y u) (f : Trail δ P k y z) :
    ∃ S : Finset ℝ, S.card ≤ m+n+k+1 ∧ Link δ S x u ∧ Link δ S x z ∧ ∀ a ∈ S, P a := by
  obtain ⟨S, hs, hu, hS⟩ := h
  obtain ⟨T, ht, hv, hT⟩ := g
  obtain ⟨U, hr, hw, hU⟩ := f
  have h₁ : S ⊆ S ∪ T ∪ U := Finset.subset_union_left.trans Finset.subset_union_left
  have h₂ : T ⊆ S ∪ T ∪ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hc := union_count hs ht hu.stop hv.start
  refine ⟨S ∪ T ∪ U, union_count hc hr (Finset.mem_union_left _ hu.stop) hw.start,
    (hu.more h₁).join (hv.more h₂), (hu.more h₁).join (hw.more Finset.subset_union_right), ?_⟩
  intro a ha
  exact (Finset.mem_union.mp ha).elim
    (fun he => (Finset.mem_union.mp he).elim (hS a) (hT a)) (hU a)

theorem Trail.repeat (v : ℕ → ℝ) (ha : P (v 0))
    (hs : ∀ j < n, Trail δ P m (v j) (v (j+1))) :
    Trail δ P (n*m) (v 0) (v n) := by
  induction n with
  | zero => simpa using (Trail.still (δ := δ) ha)
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih (fun j h => hs j (by omega))).join (hs n (by omega))

theorem Trail.line (v : ℕ → ℝ) (ha : ∀ j ≤ n, P (v j))
    (hs : ∀ j < n, v (j+1)-v j = 1-δ ∨ v (j+1)-v j = -1) :
    Trail δ P n (v 0) (v n) := by
  simpa only [Nat.mul_one] using Trail.repeat (n := n) v (ha 0 (by omega))
    (fun j hj => Trail.edge (ha j hj.le) (ha _ hj) (hs j hj))

end GapProfile
end

/-! ### ProfileLayers -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The allowed heights in one block are translates of integers
shortened by at most m discounts. -/

def Layer (δ a : ℝ) (m : ℕ) (x : ℝ) :=
  ∃ n : ℤ, ∃ j : ℕ, j ≤ m ∧ x = a+n-δ*j

variable {m k : ℕ} {δ a x y : ℝ} {S : Finset ℝ}

theorem discount_order (hp : 0 ≤ δ) (h : k ≤ m) :
    δ * k ≤ δ * (m:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp

theorem Layer.safe (hx : Layer δ a m x) (hy : Layer δ a m y)
    (hp : 0 ≤ δ) (hb : δ*m ≤ 1-δ) : Safe δ x y := by
  obtain ⟨l, i, hi, rfl⟩ := hx
  obtain ⟨n, j, hj, rfl⟩ := hy
  have h₁ := discount_order hp hi
  have h₂ := discount_order hp hj
  have h₃ := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) i)
  have h₄ := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) j)
  rcases le_or_gt n l with hn | hn
  · exact Or.inl (by linarith [show (n:ℝ) ≤ l by exact_mod_cast hn])
  by_cases he : n = l+1
  · rw [he, Int.cast_add, Int.cast_one]
    rcases le_or_gt j i with h | h
    · exact Or.inr (by linarith [discount_order hp h])
    have hv := discount_order hp (show i+1 ≤ j from h)
    rw [Nat.cast_add, Nat.cast_one] at hv
    exact Or.inl (by linarith)
  have hw : (l:ℝ)+2 ≤ n := by exact_mod_cast (show l+2 ≤ n by omega)
  exact Or.inr (by linarith)

theorem Layer.next (hx : Layer δ 0 m x) (hp : 0 ≤ δ) :
    x ≤ 0 ∨ 1-δ*m ≤ x := by
  obtain ⟨n, j, hj, rfl⟩ := hx
  rcases le_or_gt n 0 with h | h
  · have he : (n:ℝ) ≤ 0 := by exact_mod_cast h
    exact Or.inl (by linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) j)])
  have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact Or.inr (by linarith [discount_order hp hj])

def FloorLayer (δ : ℝ) (m : ℕ) (z a : ℝ) := Layer δ 0 m a ∧ z ≤ a

theorem layer_witness {d : ℕ} {z : ℝ} (hp : 0 < δ) (hw : δ ≤ 1-δ*m)
    (hc : S.card ≤ d) (hu : Link δ S 0 (1-δ*m)) (hd : Link δ S 0 z)
    (hs : ∀ a ∈ S, FloorLayer δ m z a)
    (he : δ*(-z) = (1-δ)*(1-δ*m)) : Witness d δ S (1-δ*m) z := by
  refine ⟨hc, ?_, ?_, fun a ha => (hs a ha).2, hu, hd, hw, he⟩
  · exact fun a ha b hb => (hs a ha).1.safe (hs b hb).1 hp.le (by linarith)
  exact fun a ha => (hs a ha).1.next hp.le

end GapProfile
end
