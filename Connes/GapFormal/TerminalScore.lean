import Connes.GapFormal.Segment
import Connes.Dinur.BridgeWalsh.Bilateral

/-! Dinur/paper/data.tex and bilateral.tex, lem:both.
The same answer carries a pair of strings and possibly several old answers.
A cell-specific local readout selects which old answer to test. -/
noncomputable section
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeWalsh
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The two reported strings represent characters in each local basis. -/
abbrev Pair (m : ℕ) := Bits m × Bits m

/-- Use the mask as the first argument, so that the chord endpoints have exactly the same
orientation as in the Walsh lemmas. -/
def charOf {m : ℕ} (s : Bits m) : Character (Bits m) :=
  ⟨fun u => (dot m).bit u s,(dot m).left s⟩

variable {m K : ℕ} {A B U V : Type} (l : A → Pair m) (r : B → Pair m)

/-- Entry order is a,b then c,d then g,h on the left. On the right the order is A,C then B,D then
E,F. The functions can ignore all refinements. -/
def gridOf : BinaryGrid m K A B :=
  ⟨fun a => charOf (l a).1,fun a => charOf (l a).2,
    fun a => charOf (l a).1,fun a => charOf (l a).2,
    fun _ a => charOf (l a).1,fun _ a => charOf (l a).2,
    fun b => charOf (r b).1,fun b => charOf (r b).1,
    fun b => charOf (r b).2,fun b => charOf (r b).2,
    fun b => charOf (r b).1,fun b => charOf (r b).2⟩

variable [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {v : ℝ}

/-- Each of the four old tests uses a different pair of local readouts. -/
structure DataChecks (G : Game (Bits m) (Bits m) U V) (l : A → Pair m) (r : B → Pair m)
    (e11 e12 e21 e22 : A → B → Bool) where
  f11 : A → U
  f12 : A → U
  f21 : A → U
  f22 : A → U
  g11 : B → V
  g12 : B → V
  g21 : B → V
  g22 : B → V
  h11 : e11 = fun a b => G.V (l a).2 (r b).2 (f11 a) (g11 b)
  h12 : e12 = fun a b => G.V (l a).1 (r b).2 (f12 a) (g12 b)
  h21 : e21 = fun a b => G.V (l a).2 (r b).1 (f21 a) (g21 b)
  h22 : e22 = fun a b => G.V (l a).1 (r b).1 (f22 a) (g22 b)

variable {e11 e12 e21 e22 : A → B → Bool}

/-- The bilateral old-value obstruction on the actual four data cells. Both paths use the full
strings of their respective masks. -/
theorem four_events (G : Game (Bits m) (Bits m) U V) (hq : G.qValue ≤ v)
    (law : ∀ x y, G.μ x y = unif x * unif y) (hv : 0 ≤ v) (hu : v < 1)
    (D : DataChecks G l r e11 e12 e21 e22) (S : Board (Labels K) A B ι κ)
    (x : ι × κ → ℂ) (hx : BridgeJoin.sq x = 1) :
    Real.sqrt ((event x S.row1 S.col2 e12 + event x S.row2 S.col1 e21 +
      (event x S.row1 S.col1 e11 + event x S.row2 S.col2 e22)) / 4) ≤
    Real.sqrt v + Real.sqrt (1-v) * Real.sqrt
      ((S.cubeMean (gridOf l r) (dot m) x unif +
        S.swap.cubeMean (gridOf l r).swap (dot m) x unif)/4) := by
  let P : Cell (Bits m) A B ι κ := ⟨S.row1,S.col2,fun a => (l a).1,fun b => (r b).2⟩
  let R : Cell (Bits m) A B ι κ := ⟨S.row2,S.col1,fun a => (l a).2,fun b => (r b).1⟩
  let P' : Cell (Bits m) A B ι κ := ⟨S.row1,S.col1,fun a => (l a).2,fun b => (r b).2⟩
  let R' : Cell (Bits m) A B ι κ := ⟨S.row2,S.col2,fun a => (l a).1,fun b => (r b).1⟩
  have h := game_uniform (ι:=ι) (κ:=κ) G hq law (BridgeWalsh.Code.same _)
    (BridgeWalsh.Code.same _)
  have h₂ := P.bilateral R (dot m) (dot_symm m) (dot_inj m) hv
    (h.answers D.f12 D.g12) (h.answers D.f21 D.g21) P' R' (dot m) (dot_symm m)
    (dot_inj m) (h.answers D.f11 D.g11) (h.answers D.f22 D.g22) hu x
  rw [hx,Real.sqrt_one,mul_one,
    Cell.chord_cube _ _ _ S (gridOf l r) x rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    Cell.chord_cube _ _ _ S.swap (gridOf l r).swap x rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)] at h₂
  simp only [D.h12,D.h21,D.h11,D.h22]
  exact h₂

end

/-! Dinur/paper/segment.tex, eq:terminal-power. Scalar rescaling for
the mean of the four data cells and the two uniform squared chords. -/
section
open Real
set_option maxHeartbeats 800000

/-- If each tested old win can move by at most b in norm, so can the root mean square. This form
only needs one cell below the average. -/
lemma four_average {s p a b x y z t : ℝ} (hp : 0 ≤ p)
    (h₁ : s ≤ √(p*x) + b) (h₂ : s ≤ √(p*y) + b)
    (h₃ : s ≤ √(p*z) + b) (h₄ : s ≤ √(p*t) + b)
    (h : √((x+y+(z+t))/4) ≤ a) : s ≤ √p * a + b := by
  have he {u} (hu : u ≤ (x+y+(z+t))/4) : √(p*u) + b ≤ √p * a + b := by
    rw [Real.sqrt_mul hp]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hu).trans h) (Real.sqrt_nonneg p)) b
  by_contra! hn
  have ha : (x+y+(z+t))/4 < x := lt_of_not_ge fun h' => hn.not_ge (h₁.trans (he h'))
  have hb : (x+y+(z+t))/4 < y := lt_of_not_ge fun h' => hn.not_ge (h₂.trans (he h'))
  have hc : (x+y+(z+t))/4 < z := lt_of_not_ge fun h' => hn.not_ge (h₃.trans (he h'))
  have hd : (x+y+(z+t))/4 < t := lt_of_not_ge fun h' => hn.not_ge (h₄.trans (he h'))
  linarith only [ha,hb,hc,hd]

/-- Absorb the normalization of both squared path bounds into the final price. -/
theorem terminal_price (c : Rates) {p v β s a b : ℝ} (hp : 0 < p)
    (hv : v < 1) (hb : β < 1)
    (ha : a ≤ c.chord ^ 2 * ((1-p)/(p*(1-β))))
    (hd : b ≤ c.chord ^ 2 * ((1-p)/(p*(1-β))))
    (h : s ≤ √p * (√v + √(1-v)*√((a+b)/4)) + c.step * √(1-p)) :
    s ≤ √p*√v + c.endPrice β v * √(1-p) := by
  have hv' := sub_pos.mpr hv
  have hb' := sub_pos.mpr hb
  have hw : (a+b)/4 ≤ c.chord^2 * ((1-p)/(2*p*(1-β))) := by
    have h₂ := add_le_add ha hd
    rw [show c.chord^2 * ((1-p)/(2*p*(1-β))) =
      (c.chord^2 * ((1-p)/(p*(1-β))) + c.chord^2 * ((1-p)/(p*(1-β)))) / 4 by field_simp; ring]
    exact div_le_div_of_nonneg_right h₂ (by norm_num)
  have he : √p * (√(1-v)*√((a+b)/4)) ≤
      c.chord * √((1-v)/(2*(1-β))) * √(1-p) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul hv'.le, ← Real.sqrt_mul hp.le,
      ← Real.sqrt_sq c.chord_nn, ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity))]
    congr 1
    rw [Real.sq_sqrt (sq_nonneg _)]
    field_simp
  unfold Rates.endPrice
  linarith only [he,h]

end

/-! Dinur/paper/segment.tex, eq:terminal-power. Apply the two simultaneous
path estimates to the same four extra tests in the extracted distribution. -/
section
open MIPStar.Connes.Dinur BridgeJoin BridgePath Real
open scoped Classical
set_option maxHeartbeats 1800000

variable {X Y A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    {m K n : ℕ} [NeZero K] {s v : ℝ} {c : Rates}
    {a : X → ℝ} {b : Y → ℝ} {d : X → Y → ℝ} {bad extra : X → Y → A → B → Bool}

/-- Terminal inequality for every positive score. The actual value bound will eliminate the
intermediate mass p using s ≤ p ≤ 1. -/
theorem terminal_score (W : Family m K n) (hn : 0 < n) (R : Roles X Y (Labels K))
    (fit : Fits R c a b d) (l : A → Pair m) (r : B → Pair m)
    (G : Game (Bits m) (Bits m) U V) (hval : G.qValue ≤ v)
    (law : ∀ x y, G.μ x y = unif x * unif y) (hv : 0 ≤ v) (hu : v < 1)
    (agree : Agrees (W.charts.geometry.sample (gridOf l r)) (R.tests bad))
    (data : DataChecks G l r (extra R.r₁ R.c₁) (extra R.r₁ R.c₂)
      (extra R.r₂ R.c₁) (extra R.r₂ R.c₂))
    (h : Guarantee A B a b d bad extra s) (hs₀ : 0 < s) :
    ∃ p : ℝ, s ≤ p ∧ p ≤ 1 ∧ √s ≤ √p*√v + c.endPrice (bias K n) v * √(1-p) := by
  obtain ⟨ι,κ,_,_,_,_,p,u,⟨S⟩,hs,hp,hf,he⟩ := h
  have ht := hs₀.trans_le hs
  have hb : bias K n < 1 := by
    simpa only [Source.beta, Fintype.card_fin, bias] using Source.beta_lt_one (Fin K) hn
  have cubes := R.uniform S ht hp fit hf W.charts.geometry hn W.good agree
  simp only [Source.beta, Fintype.card_fin] at cubes
  have obs := four_events l r G hval law hv hu data (R.board S) S.unit (S.unit_sq ht)
  have move (x y) (hx : a x = c.t) (hy : b y = c.b) :
      √s ≤ √(p * event S.unit (S.P x) (S.Q y) (extra x y)) + c.step*√(1-p) := by
    have h₁ := (Real.sqrt_le_sqrt (he x y)).trans (S.additional hp x y (extra x y))
    rwa [S.unit_eval ht, hx, hy] at h₁
  refine ⟨p,hs,hp,terminal_price c ht hu hb cubes.1 cubes.2 ?_⟩
  exact four_average ht.le (move _ _ fit.a1 fit.b2) (move _ _ fit.a2 fit.b1)
    (move _ _ fit.a1 fit.b1) (move _ _ fit.a2 fit.b2) obs

/-- Uniform upper estimate taken before the supremum. -/
theorem terminal_cap {p v C s : ℝ} (hs : 0 < s) (hsv : s ≤ p) (hp : p ≤ 1)
    (hv : 0 ≤ v) (hc : C ≤ 0.964607) (hu : v ≤ 0.000317)
    (h : √s ≤ √p*√v + C * √(1-p)) : s < 0.495 := by
  have hr := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg v)
  rw [Real.sqrt_one,one_mul] at hr
  have h₁ := h.trans (add_le_add hr (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
  apply Inspection.end_binary (x:=√(1-p)) (a:=√v)
  · rw [Real.sq_sqrt (sub_nonneg.mpr hp)]
    linarith only [hsv]
  · rwa [Real.sq_sqrt hv]
  · exact (Real.sqrt_nonneg _).trans h₁
  · exact (Real.sq_sqrt hs.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2)

end

end MIPStar.GapFormal.Affine
