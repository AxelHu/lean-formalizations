module
public import PrefixChoice.ExtraLeaves

/-!
# A rolling-window rectangle bound, including the bounded regime
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {U V : Type} {d : ℕ}

/-- d surplus edges over the designated completions use at most d old rows
and d extra columns. Fill to r rows with a single common column. -/
theorem surplus_rectangle [DecidableEq U] [DecidableEq V] [Fintype V] (S : Finset (U × V))
    (hd : d ≤ r) (hp : r * Fintype.card V < #(S.image Prod.fst))
    (hs : #(S.image Prod.fst) + d ≤ #S) :
    ∃ s ⊆ S, #s = r+d ∧ #(s.image Prod.fst) ≤ r ∧ #(s.image Prod.snd) ≤ 2*d+1 := by
  let P := S.image Prod.fst
  have hn : 0 < #S := lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) card_image_le
  obtain ⟨w,_⟩ := card_pos.mp hn
  obtain ⟨f,hf⟩ := representatives S ⟨w.2⟩
  let g (x : U) := (x,f x)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have hex : d ≤ #(S \ P.image g) := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_image_of_injective _ hg]
    change #P + d ≤ #S at hs
    omega
  obtain ⟨D,hD,hdD⟩ := exists_subset_card_eq hex
  let A := D.image Prod.fst
  have hA : A ⊆ P := image_mono _ (hD.trans sdiff_subset)
  have hnA : #A ≤ d := card_image_le.trans hdD.le
  obtain ⟨b,hb⟩ := common_value f r hp
  let B := P.filter fun x => f x = b
  have hrB : r ≤ #(A ∪ B) := hb.trans (card_le_card subset_union_right)
  obtain ⟨R,hR,hR',hr⟩ := exists_subsuperset_card_eq
    subset_union_left (hnA.trans hd) hrB
  have hu : R ⊆ P := hR'.trans (union_subset hA (filter_subset _ _))
  have he : R.image g ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hf x (hu hx)
  have hx : Disjoint (R.image g) D :=
    disjoint_left.mpr fun _ hz hd' => (mem_sdiff.mp (hD hd')).2 (image_mono _ hu hz)
  refine ⟨_,union_subset he (hD.trans sdiff_subset),?_,?_,?_⟩
  · rw [card_union_of_disjoint hx,card_image_of_injective _ hg,hdD,hr]
  · refine le_trans (card_le_card (show _ ⊆ R from ?_)) hr.le
    intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hy
    · exact hR (mem_image_of_mem _ hz)
  · let C := insert b (A.image f ∪ D.image Prod.snd)
    have hc : ((R.image g ∪ D).image Prod.snd) ⊆ C := by
      intro x ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        rcases mem_union.mp (hR' hy) with ha|hb
        · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ ha))
        · exact mem_insert.mpr (Or.inl (mem_filter.mp hb).2)
      · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hz))
    refine (card_le_card hc).trans ((card_insert_le _ _).trans ?_)
    have hev := (card_union_le (A.image f) (D.image Prod.snd)).trans
      (Nat.add_le_add card_image_le card_image_le)
    omega

theorem Mesh.rolling [Fintype α] (hm : Mesh H r) (hc : Capped H T K (n+l))
    (hd : 2*d+1 ≤ r) (hk : K < r+d)
    (hp : r * Fintype.card α ^ l < #(nodes T n)) :
    #(nodes T (n+l)) < #(nodes T n) + d := by
  by_contra! he
  obtain ⟨s,hs,hm',hx,hy⟩ := surplus_rectangle (leaves T n l)
    (show d ≤ r by omega) (by simpa only [Fintype.card_fun,Fintype.card_fin,leaf_fst] using hp)
    (by rw [leaf_fst,count_leaves]; exact he)
  have := hm.rectangle hc hs hx (hy.trans hd)
  omega

theorem Mesh.bounded_tier [Fintype α] (hm : Mesh H r) (hr : 3 ≤ r)
    (hk : K ≤ r) (n : ℕ) : MaxBound H K n (1+r*Fintype.card α*Fintype.card α) := by
  induction n with
  | zero =>
    intro T _
    exact (card_words T 0).trans (by simp)
  | succ n ih =>
    intro T hc
    by_cases hp : r * Fintype.card α < #(nodes T n)
    · have ha := hm.rolling (d := 1) hc hr (by omega) (by simpa using hp)
      exact (Nat.le_of_lt_succ ha).trans (ih T (hc.shorten (by omega)))
    · rw [count_nodes T n 1]
      calc
        _ ≤ ∑ _x ∈ nodes T n, Fintype.card α := by
          apply sum_le_sum
          exact fun x _ => by simpa using card_words (tails T x) 1
        _ = #(nodes T n) * Fintype.card α := by simp
        _ ≤ _ := (Nat.mul_le_mul_right _ (not_lt.mp hp)).trans (by omega)

end PrefixChoice.Window
