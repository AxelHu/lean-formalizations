import QuadUniform

/-! A uniform interior interval on either child, for every quadratic.
The entire successful descendant is quantitatively inside, so the
result can also be iterated for a boundary probability estimate. -/

noncomputable section
namespace Critical.Cantor.Quad

variable {K : Set Point} {g : Point → ℝ}

theorem margin (k : Attractor K) {L e : ℝ} (r : Reading K g L)
    (he : 0 < e) (h : Rises K g e) {x : Point} (hx : x ∈ K) :
    g 0 + e/2 ≤ g (left (right x)) ∧ g (left (right x)) + e/2 ≤ g endPoint := by
  have f : Forward 0 (left (right 0)) := by
    simpa only [left_zero] using left_forward overlaps.1
  have lo := h _ k.start _ (k.in_left (k.in_right k.start)) f
  have hi := h _ (k.in_left k.finish) _ k.finish overlaps.2.2
  have a : (1:ℝ)/2 ≤ left (right 0) 0 - (0:Point) 0 := by norm_num [left,right,drift]
  have b : (1:ℝ)/2 ≤ endPoint 0 - left endPoint 0 := by norm_num [left,endPoint]
  have t : g (left (right x)) ∈ Set.Icc (g (left (right 0))) (g (left endPoint)) := by
    have c := ((r.child₀ k).child₁ k).interval k
    simp only [Function.comp_apply,right_end] at c
    rw [← c]
    exact ⟨x,hx,rfl⟩
  constructor
  · linarith only [lo,t.1,mul_le_mul_of_nonneg_left a he.le]
  · linarith only [hi,t.2,mul_le_mul_of_nonneg_left b he.le]

def Buffer (K : Set Point) (g : Point → ℝ) (i : Bool) (N : ℕ) (b : ℝ) :=
  ∃ w : List Bool, w.length ≤ N ∧ Set.MapsTo (word w) K (branch i '' K) ∧
    ∀ x ∈ K, ∀ y : ℝ, |y-g (word w x)| ≤ b → y ∈ g '' (branch i '' K)

theorem Buffer.mono {i : Bool} {N M : ℕ} {b c : ℝ} (v : Buffer K g i N b)
    (t : N ≤ M) (m : c ≤ b) : Buffer K g i M c := by
  obtain ⟨w,len,incl,u⟩ := v
  exact ⟨w,len.trans t,incl,fun x hx y hy => u x hx y (hy.trans m)⟩

theorem panel (k : Attractor K) {p : Coeff} {i : Bool} {N : ℕ} {e : ℝ}
    (f : Found K i p N e) (he : 0 < e) (t : ℝ) :
    Buffer K (fun x => eval p x+t) i (N+2) (e/2) := by
  obtain ⟨w,s,len,incl,hs,h⟩ := f
  have r := read k p w hs he h
  refine ⟨w ++ [false,true],by simpa using len,?_,?_⟩
  · rw [append]
    exact incl.comp (k.in_word [false,true])
  intro x hx y hy
  let z := word w (left (right x))
  change |y-(eval p (word (w ++ [false,true]) x)+t)| ≤ e/2 at hy
  rw [append] at hy
  change |y-(eval p z+t)| ≤ e/2 at hy
  have b : |s*(y-t) - s*eval p z| ≤ e/2 := by
    rw [← mul_sub,abs_mul,hs,one_mul,show y-t-eval p z = y-(eval p z+t) by ring]
    exact hy
  have m := margin k r he h hx
  change s*eval p (word w 0)+e/2 ≤ s*eval p z ∧
    s*eval p z+e/2 ≤ s*eval p (word w endPoint) at m
  have a : s*(y-t) ∈ Set.Icc (s*eval p (word w 0)) (s*eval p (word w endPoint)) := by
    constructor <;> linarith only [m,abs_le.mp b]
  have im := r.interval k
  simp only at im
  rw [← im] at a
  obtain ⟨v,hv,equal⟩ := a
  have nz := abs_pos.mp (show 0 < |s| by rw [hs]; norm_num)
  have eq : eval p (word w v) = y-t := mul_left_cancel₀ nz equal
  exact ⟨word w v,incl hv,(eq_add_of_sub_eq eq.symm).symm⟩

def Uniform (K : Set Point) (N : ℕ) (δ : ℝ) :=
  ∀ {g : Point → ℝ}, Rep g → ∀ i : Bool, ∀ R : ℝ, 0 < R →
    (∃ x ∈ K, ∃ y ∈ K, R ≤ |g x-g y|) → Buffer K g i N (δ*R)

theorem uniform_buffer (k : Attractor K) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Uniform K N δ := by
  obtain ⟨m,a,ap,h₀⟩ := all_coeff k false
  obtain ⟨n,b,bp,h₁⟩ := all_coeff k true
  let δ := min 1 (min (a/468) (b/468))
  refine ⟨max m n + 2,δ,by unfold δ; positivity,min_le_left _ _,?_⟩
  intro g rep i R pos width
  obtain ⟨p,t,rfl⟩ := rep
  obtain ⟨x,hx,y,hy,wid⟩ := width
  change R ≤ |eval p x+t-(eval p y+t)| at wid
  rw [add_sub_add_right_eq_sub] at wid
  have size := wid.trans (oscillation k p x hx y hy)
  have nz : p ≠ 0 := norm_pos_iff.mp (by linarith)
  have lo := norm_pos_iff.mpr nz
  cases i
  · have v : δ ≤ a/468 := (min_le_right _ _).trans (min_le_left _ _)
    refine (panel k (h₀ p nz) (mul_pos ap lo) t).mono
      (Nat.add_le_add_right (le_max_left _ _) 2) ?_
    linarith only [mul_le_mul_of_nonneg_right v pos.le,mul_le_mul_of_nonneg_left size ap.le]
  · have v : δ ≤ b/468 := (min_le_right _ _).trans (min_le_right _ _)
    refine (panel k (h₁ p nz) (mul_pos bp lo) t).mono
      (Nat.add_le_add_right (le_max_right _ _) 2) ?_
    linarith only [mul_le_mul_of_nonneg_right v pos.le,mul_le_mul_of_nonneg_left size bp.le]

end Critical.Cantor.Quad
