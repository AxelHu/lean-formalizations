module
public import CommutingLifts.LieVerticesRelativeNatural

/-!
# A codimension-one chamber fragment has a unique missing position
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}


def Vertex (E Y x : P) : Prop := ⊥ < x ∧ x ≤ E ∧ x ⊓ Y = ⊥

theorem Chamber.vertex (ha : Chamber E Y a) (hx : x ∈ a) : Vertex E Y x := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨hw,hs,_⟩ := walk_insert.mp ha.walk
  refine ⟨bot_lt_iff_ne_bot.mpr ?_,hs.high,hs.good⟩
  intro he
  have := hs.dim_eq
  rw [he,Geometry.zero] at this
  omega

theorem Walk.strict (ha : Walk E Y x a) : a.Pairwise (· < ·) := by
  induction a generalizing x with
  | nil => simp
  | cons y a ih =>
    obtain ⟨_,hw⟩ := walk_cons.mp ha
    refine List.pairwise_cons.mpr ⟨?_,ih hw⟩
    intro z hz
    obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hz
    obtain ⟨hb,hs,_⟩ := walk_insert.mp hw
    refine lt_of_le_of_ne (hb.le_end.trans hs.le) ?_
    intro he
    have hd := hs.dim_eq
    rw [hb.level,← he] at hd
    omega

theorem Walk.rank_exists (ha : Walk E Y x a) (i : ℕ) (hi : i < a.length) :
    ∃ y ∈ a, dim y = dim x + i + 1 := by
  induction a generalizing x i with
  | nil => simp at hi
  | cons y a ih =>
    obtain ⟨hs,hw⟩ := walk_cons.mp ha
    cases i with
    | zero => exact ⟨y,by simp,by simpa using hs.dim_eq⟩
    | succ i =>
      obtain ⟨z,hz,he⟩ := ih hw i (by simpa using hi)
      exact ⟨z,List.mem_cons_of_mem _ hz,by rw [he,hs.dim_eq]; omega⟩

theorem Chamber.insert_at (hc : Chamber E Y (a ++ x :: b))
    (ht : Chamber E Y t) (hi : ∀ z ∈ a ++ b, z ∈ t) : ∃ y, t = a ++ y :: b := by
  have hl : t.length = a.length + b.length + 1 := by
    have h₁ := hc.length
    have h₂ := ht.length
    simp only [List.length_append,List.length_cons] at h₁
    omega
  obtain ⟨y,hy,he⟩ := ht.walk.rank_exists a.length (by omega)
  obtain ⟨ha,hx,_⟩ := walk_insert.mp hc.walk
  have hxy : dim x = dim y := by rw [hx.dim_eq,ha.level,he]
  let u := a ++ y :: b
  have hu : u.Pairwise (fun j k => dim j < dim k) := by
    rw [← List.pairwise_map (R := (· < ·)) (f := dim)]
    have hm : u.map dim = (a ++ x :: b).map dim := by simp [u,hxy]
    rw [hm,List.pairwise_map]
    exact hc.walk.strict.imp (fun {_ _} h => Geometry.mono h)
  have hu' : u.Nodup := hu.imp fun {_ _} h eq => (ne_of_lt h) (congrArg dim eq)
  have ht' := ht.walk.strict.nodup
  have he' : u.toFinset = t.toFinset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rw [List.mem_toFinset] at hz ⊢
      rcases List.mem_append.mp hz with h | h
      · exact hi z (List.mem_append_left _ h)
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact hi z (List.mem_append_right _ h)
    · rw [List.toFinset_card_of_nodup hu',List.toFinset_card_of_nodup ht',hl]
      simp [u,add_assoc]
  have hp := (List.perm_ext_iff_of_nodup hu' ht').mpr fun z => by
    rw [← List.mem_toFinset,← List.mem_toFinset,he']
  exact ⟨y,(List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (lt_asymm h h').elim)
    hu (ht.walk.strict.imp (fun {_ _} h => Geometry.mono h)) hp).symm⟩

end
end CommutingLifts.LieVertices.Relative
