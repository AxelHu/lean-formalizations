import Ranks.Chart

/-! # Local inverse problems and sharp thresholds -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Domain

variable {d k : ℕ}
variable {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)} {μ : Measure (Col d → ℝ)}

variable {D : Set (Col d → ℝ)}

structure Domain (U : Set (Col d → ℝ)) : Prop where
  isOpen : IsOpen U
  joined : IsPreconnected U
  inhabited : U.Nonempty

def localRank (H : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ)) := height (familyOn H U)

def onChart (H : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ)) :=
  ∀ x ∈ U, AnalyticAt ℝ H (frame x)

theorem on_subdomain (hu : Domain U) (h : onChart H U)
    (ho : IsOpen D) (hn : D.Nonempty) (hs : D ⊆ U) :
    ∃ x ∈ D, Matches H (familyOn H U) x := by
  obtain ⟨g,hg,he,hy⟩ := certificate hu.isOpen hu.joined hu.inhabited (entries h)
  obtain ⟨x,hx,hg'⟩ := in_open hg he hu.joined ho hs hn
  refine ⟨x,hx,?_⟩
  rw [match_family,hy x (hs hx) hg']
  exact ⟨rfl,from_family _,fun _ _ ↦ rfl⟩

theorem same_on_open (hu : Domain U) (h : onChart H U)
    (ho : IsOpen D) (hn : D.Nonempty) (hs : D ⊆ U) :
    familyOn H D = familyOn H U := by
  obtain ⟨x,hx,hf⟩ := on_subdomain hu h ho hn hs
  funext S
  apply propext
  constructor
  · rintro ⟨Y,⟨y,hy,rfl⟩,hw⟩
    exact ⟨frame y,⟨y,hs hy,rfl⟩,hw⟩
  rw [hf.eq]
  exact fun hw ↦ ⟨frame x,⟨x,hx,rfl⟩,hw⟩

theorem local_law (hu : Domain U) (h : onChart H U) :
    RankLaw (localRank H U) ∧ Free (localRank H U) = familyOn H U := by
  obtain ⟨x,_,hm⟩ := on_subdomain hu h hu.isOpen hu.inhabited (Subset.refl U)
  unfold localRank
  rw [hm.rank]
  refine ⟨Columns.linear_rank _,?_⟩
  rw [hm.eq]
  exact funext fun S ↦ propext (strong_free _ S).symm

theorem local_global (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ Y ∈ SharpProbe.cell d, AnalyticAt ℝ H Y) :
    familyOn H U = chartFamily direction (SharpProbe.cell d) H := by
  have hu : Domain (univ : Set (Col d → ℝ)) :=
    ⟨isOpen_univ,isPreconnected_univ,univ_nonempty⟩
  rw [same_on_open hu (H := H) (fun x _ ↦ h _ (frame_mem x)) ho hn (subset_univ _)]
  unfold familyOn
  rw [full_frame]

end Domain

section Compare

variable {d k l : ℕ} {U D : Set (Col d → ℝ)} {E : Finset (Col d)}
    {ε : ℝ} {pool : Set (Spectrum d)}
    {queries : Spectrum d → Allowance → Prop}
    {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}

def reading (H : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ))
    (s : Spectrum d) (z : Allowance) := value s.cost (familyOn H U) z

def agrees (F : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ))
    (G : Mat d → Fin l → ℝ) (D : Set (Col d → ℝ))
    (s : Spectrum d) (z : Allowance) (ε : ℝ) : Prop :=
  ∃ y, |y - reading F U s z| ≤ ε ∧ |y - reading G D s z| ≤ ε

def Decodes (U D : Set (Col d → ℝ)) (pool : Set (Spectrum d))
    (queries : Spectrum d → Allowance → Prop) (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    onChart F U → onChart G D →
    (∀ s ∈ pool, ∀ z, queries s z → agrees F U G D s z ε) →
    localRank F U E = localRank G D E

/-- Restriction preserves every obstruction from the whole cell. -/
theorem Decodes.global (hu : Domain U) (hd : Domain D)
    (h : Decodes U D pool queries E ε) : Readable pool E ε := by
  intro k l F G hf hg hdata
  have h₁ := local_global hu.isOpen hu.inhabited hf
  have h₂ := local_global hd.isOpen hd.inhabited hg
  have hw := h F G (fun x _ ↦ hf _ (frame_mem x)) (fun x _ ↦ hg _ (frame_mem x))
  unfold agrees reading localRank at hw
  rw [h₁,h₂] at hw
  exact hw fun s hs z _ ↦ hdata s hs z

/-- All allowed queries with the given spectrum need only contain
the subset bills. The two domains need not meet. -/
theorem one_step (hu : Domain U) (hd : Domain D) (he : 0 ≤ ε)
    (hn : E.Nonempty) (h : Distinguishes pool E ε)
    (hq : ∀ s ∈ pool, ∀ S ⊆ E, S.Nonempty → queries s (s.cost.total S))
    (hknown : ∀ T ⊂ E, Accessible T → Decodes U D pool queries T ε) :
    Decodes U D pool queries E ε := by
  obtain ⟨s,hs,a,b,t,ha,hb,ht,hcut⟩ := h
  have hp : 0 < t := by linarith
  obtain ⟨f,hf,hg⟩ := s.test hp (positive_cut s ha hb hp hcut) hn ha hb hcut
  intro k l F G hF hG data
  have hx := hf (localRank F U) (localRank G D)
    (fun T hT ht' ↦ hknown T hT ht' F G hF hG data)
  obtain ⟨h₁,h₁'⟩ := local_law hu hF
  obtain ⟨h₂,h₂'⟩ := local_law hd hG
  obtain ⟨sub,ne,left⟩ := hg _ h₁
  have right := (hg _ h₂).2.2
  obtain ⟨y,hy,hy'⟩ := data s hs _ (hq s hs _ sub ne)
  rw [h₁'] at left
  rw [h₂',← hx] at right
  have hlt : ε < t / 2 := by linarith
  exact (left y (hy.trans_lt hlt)).symm.trans (right y (hy'.trans_lt hlt))

end Compare

section Table

variable {d k l : ℕ} {U D : Set (Col d → ℝ)} {E : Finset (Col d)}
    {ε : ℝ} {pool : Set (Spectrum d)}
    {queries : Spectrum d → Allowance → Prop}
    {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}

variable {J : Finset (Col d) → Prop}

def bills (s : Spectrum d) (z : Allowance) : Prop :=
  ∃ S : Finset (Col d), S.Nonempty ∧ z = s.cost.total S

theorem local_criterion (hu : Domain U) (hd : Domain D)
    (he : 0 ≤ ε) (hj : ClosedUnderCuts J)
    (hq : ∀ E, J E → ∀ s ∈ pool, ∀ S ⊆ E, S.Nonempty → queries s (s.cost.total S)) :
    (∀ E, J E → Decodes U D pool queries E ε) ↔
    ∀ E, J E → E.Nonempty → Distinguishes pool E ε := by
  constructor
  · exact fun h E hE hn ↦ necessary he hn (Decodes.global hu hd (h E hE))
  intro h E hE
  induction E using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · intro k l F G hf hg _
      have a := (local_law hu hf).1.bound ∅
      have b := (local_law hd hg).1.bound ∅
      exact (Nat.eq_zero_of_le_zero a).trans (Nat.eq_zero_of_le_zero b).symm
    exact one_step hu hd he hn (h T hE hn) (hq T hE)
      (fun S hs ha ↦ ih S hs (hj T hE S hs ha))

/-- For simultaneous recovery of a downward closed part of the
table, restricting to subset budgets and enlarging the unknowns
to local fields both preserve the criterion. -/
theorem transfer (hu : Domain U) (hd : Domain D)
    (he : 0 ≤ ε) (hj : ClosedUnderCuts J) :
    (∀ E, J E → Decodes U D pool bills E ε) ↔
    ∀ E, J E → Readable pool E ε :=
  (local_criterion hu hd he hj
    (fun _ _ _ _ S _ hs ↦ show bills _ _ from ⟨S,hs,rfl⟩)).trans
    (criterion he hj).symm

theorem full_criterion (hu : Domain U) (hd : Domain D)
    (he : 0 ≤ ε) (hj : ClosedUnderCuts J) :
    (∀ E, J E → Decodes U D univ bills E ε) ↔
    ∀ E, J E → Identifiable E ε := by
  rw [transfer hu hd he hj]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ full_menu

theorem threshold (hu : Domain U) (hd : Domain D) (hm : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E, Accessible E → Decodes U D univ bills E ε) ↔ ε < gap d / 2 :=
  (full_criterion hu hd he (J := Accessible) (fun _ _ _ _ hs ↦ hs)).trans
    (exact_threshold hm he)

theorem flag_threshold (hu : Domain U) (hd : Domain D) (hm : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E, OnlyFlags E → Decodes U D univ bills E ε) ↔ ε < flagGap d / 2 :=
  (full_criterion hu hd he (flags_closed d)).trans (exact_flag_threshold hm he)

end Table

end LocalTest.Masked.Ranks
end
