module
public import WeightBlocks.Spread

/-!
# Cost of a single phase if no prefix is cheap
Here U is the incoming excess divided by one third of the phase count
times the current depth.  The next phase starts at twice that depth.
-/

@[expose] public section
namespace WeightBlocks
noncomputable section

def itinerary {h : ℕ} (t : Triad h) : List ℕ :=
  t.first ++ t.second ++ t.third

def Holds {h : ℕ} (t : Triad h) (θ u U η : ℝ) : Prop :=
  ∀ l, l <+: itinerary t → gain θ l ≤ u * (U + 6*η)

variable {h : ℕ} {t : Triad h} {θ u U V η : ℝ}

theorem high_peaks (hh : Holds t θ u U η) :
    benefit t θ + 3*gain θ t.first ≤ 3*u*(U+6*η) := by
  obtain ⟨l,hl,he⟩ := peak_attained θ (itinerary t)
  have hmax := hh _ hl
  rw [he, itinerary] at hmax
  have ha := start_scan θ t.first t.second t.third
  have hb := through θ t.first t.second t.third
  have hc := end_scan θ t.first t.second t.third
  rw [gain_perm t.second_perm] at hc
  unfold benefit
  linarith only [ha,hb,hc,hmax]

theorem front_bound (hh : Holds t θ u U η) (hu : 0 < u) : -6*η ≤ U := by
  have a := hh [] ⟨itinerary t, rfl⟩
  simp only [gain, List.length_nil, List.sum_nil, Nat.cast_zero, zero_mul, sub_zero] at a
  rcases le_or_gt 0 (U+6*η) with h'|h'
  · linarith
  · exact False.elim ((mul_neg_of_pos_of_neg hu h').not_ge a)

theorem back_bound (hh : Holds t θ u U η) (hu : 0 < u)
    (he : -3*gain θ t.first = u*(2*V-U)) : -3*η ≤ V := by
  have a := hh _ List.prefix_rfl
  rw [itinerary, gain_append, gain_append, gain_perm t.second_perm, gain_perm t.third_perm] at a
  have hz : 0 ≤ u * (V + 3*η) := by linarith only [a,he]
  rcases le_or_gt 0 (V+3*η) with h'|h'
  · linarith
  · exact False.elim ((mul_neg_of_pos_of_neg hu h').not_ge hz)

theorem phase_bill (hh : Holds t θ u U η) (ha : 3/4 ≤ u) (hb : u ≤ 5/4)
    (hn : 0 ≤ η) (he : -3*gain θ t.first = u*(2*V-U)) :
    charge θ h ≤ 108 * (-gain θ t.first) + 48*(U-V) + 180*η := by
  have hu : 0 < u := by linarith
  have hU : 0 ≤ U+6*η := by linarith only [front_bound hh hu]
  have hV : 0 ≤ V+3*η := by linarith only [back_bound hh hu he]
  have hb₁ := mul_le_mul_of_nonneg_right hb hU
  have ha₁ := mul_le_mul_of_nonneg_right ha hV
  have hc : -3 * gain θ t.first ≥ 3/2*V - 5/4*U - 3*η := by
    linarith only [hb₁, ha₁, he]
  have hp := high_peaks hh
  have hcost := prefix_gain t θ
  unfold score at hcost
  rcases le_total 0 (gain θ t.first) with hp'|hn'
  · rw [abs_of_nonneg hp'] at hcost
    linarith only [hcost,hp,hc,hU,hV,hb₁,hn]
  · rw [abs_of_nonpos hn'] at hcost
    linarith only [hcost,hp,hc,hU,hV,hb₁,hn]

end
end WeightBlocks
