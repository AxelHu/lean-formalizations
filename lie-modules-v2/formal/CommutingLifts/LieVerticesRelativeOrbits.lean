module
public import CommutingLifts.LieVerticesRelativeTranslations

/-!
# Translating a whole chamber off the zero section
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P} {G : Type} [AddCommGroup G]

namespace Translations

variable [Fintype G] {p : ℕ} {m : Translations G E D}
    {A : Type} [AddCommGroup A] {f : List P → A}

theorem Fibres.full_flag (L : m.Fibres H p) (ha : Chamber E D a) :
    ∃! u : G, Inside H (m.send u a) := by
  have he (u : G) : Inside H (m.send u a) ↔ (m.move u).perm (finish ⊥ a) ≤ H := by
    have hg := (m.send_chamber u a).mpr ha
    have hfin := (m.move u).finish_map ⊥ a
    rw [map_bot] at hfin
    change finish ⊥ (m.send u a) = _ at hfin
    rw [← hfin]
    exact ⟨fun h => h.bound bot_le,
      fun h _ hz => (hg.walk.bounds hz).2.trans h⟩
  simp_rw [he]
  exact L.full _ (ha.walk.end_le bot_le) (ha.walk.end_good (by simp))
    (by rw [ha.finish_rank,ha.length])

theorem Fibres.alone (L : m.Fibres H p) (ha : Chamber E D a) (hi : Inside H a)
    {u : G} (hu : Inside H (m.send u a)) : u = 0 :=
  (L.full_flag ha).unique hu (by rwa [m.send_zero])

def spread (m : Translations G E D) (H : P) (f : List P → A) (a : List P) :=
  ∑ u : G, portion H f (m.send u a)

theorem spread_constant (m : Translations G E D) (H : P) (f : List P → A) :
    m.Constant (m.spread H f) := by
  intro u a
  simp only [spread,← m.send_add]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => portion H f (m.send v a))

theorem embed_on (h : Cut E H) (hd : Side E H D) (hf : OnFlags H (D ⊓ H) f) :
    OnFlags E D (portion H f) := by
  intro a hn
  rw [portion] at hn
  split at hn
  next ha => exact (h.chamber_slice hd ha).mpr (hf hn)
  next => contradiction

theorem spread_on (m : Translations G E D) (h : Cut E H) (hd : Side E H D)
    (hf : OnFlags H (D ⊓ H) f) : OnFlags E D (m.spread H f) := by
  intro a hn
  by_contra ha
  apply hn
  apply sum_eq_zero
  intro u _
  by_contra hu
  exact ha ((m.send_chamber u a).mp (embed_on h hd hf hu))

theorem Fibres.down_up (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hf : OnFlags H (D ⊓ H) f) : portion H (m.spread H f) = f := by
  funext a
  by_cases ha : Chamber H (D ⊓ H) a
  · have hu := (h.chamber_slice hd ha.inside).mpr ha
    rw [portion,ite_eq_left ha.inside,spread,sum_eq_single (0 : G)]
    · rw [m.send_zero,portion,ite_eq_left ha.inside]
    · intro u _ hne
      exact ite_eq_right (fun he => hne (L.alone hu ha.inside he))
    · simp
  · have h₀ : f a = 0 := Classical.byContradiction fun hn => ha (hf hn)
    rw [h₀,portion]
    split
    next hi =>
      by_contra hn
      exact ha ((h.chamber_slice hd hi).mp (m.spread_on h hd hf hn))
    next => rfl

theorem Fibres.up_down (L : m.Fibres H p) (hf : OnFlags E D f)
    (hc : m.Constant f) : m.spread H (portion H f) = f := by
  funext a
  by_cases ha : Chamber E D a
  · obtain ⟨u,hu,huniq⟩ := L.full_flag ha
    rw [spread,sum_eq_single u]
    · rw [portion,ite_eq_left hu,portion,ite_eq_left hu,hc]
    · intro v _ hn
      exact ite_eq_right (fun hv => hn (huniq v hv))
    · simp
  · have h₀ : f a = 0 := Classical.byContradiction fun hn => ha (hf hn)
    simp only [spread,portion,hc _ a,h₀,ite_self,sum_const_zero]

end Translations

end
end CommutingLifts.LieVertices.Relative
