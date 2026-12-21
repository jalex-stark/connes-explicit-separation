import Connes.Dinur.BridgeJoin.Move
import Connes.Dinur.BridgePath.Interface
import Connes.Dinur.BridgeJoin.Unit
import Connes.Dinur.BridgeJoin.Guarantee
import Connes.Dinur.BridgePath.Normalize
import Connes.Dinur.BridgePath.Family
import Connes.Dinur.BridgeHybrid.Bound
import Connes.Dinur.BridgeClosed.Matching
import Connes.Dinur.BridgeClosed.Scalar

/-! segment.tex, eq:chordprice. Coefficients for a character-square trial at two depths per side. -/
/- Adapted from the draft Dinur/BridgeJoin/Budget.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin

section
open MIPStar.Connes.Dinur.BridgePath

/-- All eight fields are squared coefficients before taking norms. -/
structure Rates where
  t : ℝ
  r : ℝ
  b : ℝ
  l : ℝ
  tb : ℝ
  tl : ℝ
  rb : ℝ
  rl : ℝ

namespace Rates
variable (c : Rates)

/-- Sum of the two ordinary local change bounds. -/
def step := Real.sqrt c.t + Real.sqrt c.b
/-- Comparison cost at two ordinary prefixes. -/
def ordinary := cost c.t c.b c.tb
/-- Comparison cost at an ordinary row and the short column. -/
def corner := cost c.t c.l c.tl
/-- Cost of the middle change involving a special row. -/
def mid := Real.sqrt c.b + Real.sqrt c.rb
/-- Cost of the change involving both special prefixes. -/
def special := Real.sqrt c.l + Real.sqrt c.rl

/-- Combined chord bound for the four kinds of cell. -/
def chord := chordPrice (Real.sqrt c.r) c.ordinary c.corner c.mid c.special

/-- Closed-trial price after the hybrid and the biased-mask correction. -/
def closedPrice (β : ℝ) := (1+4*Real.sqrt 2)*c.ordinary + c.chord/Real.sqrt (1-β)
/-- Terminal price with the final value and mask bias corrections. -/
def endPrice (β v : ℝ) := c.step + c.chord*Real.sqrt ((1-v)/(2*(1-β)))

/-- Ratio of nonzero binary vector counts. -/
def ratio (a b : ℕ) : ℝ := ((2:ℝ)^a-1)/(2^b-1)
/-- Rank survival lower bound for a binary prefix of length r. -/
def survival (r k : ℕ) : ℝ := 1 - ((2:ℝ)^r-1)/2^k

/-- b,c are the question widths, h,j the flag widths, r,l the two output widths, t the ordinary
left depth and u the third right depth. -/
def bits (b c h j r l t u : ℕ) : Rates :=
  let g := survival r (b-h) * survival l (c-j)
  let f := fun x y => max (ratio x h) (ratio y j) / g
  ⟨ratio t (b-h),ratio r (b-h),ratio 2 (c-j),ratio u (c-j),f t 2,f t u,f r 2,f r u⟩

end Rates

end

/-! segment.tex, sec:segment. Apply both paths to the measurements and all three vectors supplied
by the extraction. No premises about the operator norms of individual edges or of state changes
remain. -/

/- Adapted from the draft Dinur/BridgeJoin/Segment.lean. -/
section
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgePath
open scoped MatrixOrder
set_option maxHeartbeats 2000000

/-- Assign ordinary and label-dependent row prompts and the three columns. -/
structure Roles (X Y L : Type) where
  r₁ : X
  r₂ : X
  r₃ : L → X
  c₁ : Y
  c₂ : Y
  c₃ : Y

variable {X Y L : Type} (R : Roles X Y L)

/-- Match local and joint coefficients to their roles at every relevant cell. -/
structure Fits (c : Rates) (a : X → ℝ) (b : Y → ℝ) (d : X → Y → ℝ) : Prop where
  a1 : a R.r₁ = c.t
  a2 : a R.r₂ = c.t
  a3 : ∀ z, a (R.r₃ z) = c.r
  b1 : b R.c₁ = c.b
  b2 : b R.c₂ = c.b
  b3 : b R.c₃ = c.l
  d11 : d R.r₁ R.c₁ = c.tb
  d12 : d R.r₁ R.c₂ = c.tb
  d13 : d R.r₁ R.c₃ = c.tl
  d21 : d R.r₂ R.c₁ = c.tb
  d22 : d R.r₂ R.c₂ = c.tb
  d23 : d R.r₂ R.c₃ = c.tl
  d31 : ∀ z, d (R.r₃ z) R.c₁ = c.rb
  d32 : ∀ z, d (R.r₃ z) R.c₂ = c.rb
  d33 : ∀ z, d (R.r₃ z) R.c₃ = c.rl

namespace Roles
variable {A B ι κ : Type} [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : ℝ} {a : X → ℝ} {b : Y → ℝ} {d : X → Y → ℝ} {c : Rates}
    {m : X → Y → A → B → ℝ} (S : Transfer ι κ p a b m)

/-- Restrict the extracted measurements to the square's roles. -/
def board : Board L A B ι κ :=
  ⟨S.P R.r₁,S.P R.r₂,fun z => S.P (R.r₃ z),S.Q R.c₁,S.Q R.c₂,S.Q R.c₃⟩

/-- Read the failure predicates at the corresponding cells of the board. -/
def tests (bad : X → Y → A → B → Bool) : Tests L A B :=
  ⟨bad R.r₁ R.c₁, bad R.r₁ R.c₂, bad R.r₁ R.c₃,
   bad R.r₂ R.c₁, bad R.r₂ R.c₂, bad R.r₂ R.c₃,
   fun z => bad (R.r₃ z) R.c₁, fun z => bad (R.r₃ z) R.c₂, fun z => bad (R.r₃ z) R.c₃⟩

variable {bad : X → Y → A → B → Bool}

/-- Derive both path bounds from the same extracted measurements and vectors. -/
theorem costs (hp : p ≤ 1) (fit : Fits R c a b d)
    (h : ∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p)) :
    Costs (R.board S) S.ξ (fun z => S.ρ (R.r₃ z)) (R.tests bad)
      (Real.sqrt c.r * Real.sqrt (1-p))
      (c.ordinary * Real.sqrt (1-p)) (c.corner * Real.sqrt (1-p))
      (c.mid * Real.sqrt (1-p)) (c.special * Real.sqrt (1-p)) := by
  have href (x y) := S.fail_ref hp x y (bad x y) (h x y)
  have hmid (x y) := S.fail_mid hp x y (bad x y) (h x y)
  constructor
  · intro z
    rw [chord,sq_comm,← fit.a3 z]
    exact root_bound hp (S.first _)
  · simpa only [Rates.ordinary, board,tests,fit.a1,fit.b1,fit.d11] using href R.r₁ R.c₁
  · simpa only [Rates.ordinary, board,tests,fit.a1,fit.b2,fit.d12] using href R.r₁ R.c₂
  · simpa only [Rates.corner, board,tests,fit.a1,fit.b3,fit.d13] using href R.r₁ R.c₃
  · simpa only [Rates.ordinary, board,tests,fit.a2,fit.b1,fit.d21] using href R.r₂ R.c₁
  · simpa only [Rates.ordinary, board,tests,fit.a2,fit.b2,fit.d22] using href R.r₂ R.c₂
  · simpa only [Rates.corner, board,tests,fit.a2,fit.b3,fit.d23] using href R.r₂ R.c₃
  · intro z
    simpa only [Rates.mid, board,tests,fit.b1,fit.d31] using hmid (R.r₃ z) R.c₁
  · intro z
    simpa only [Rates.mid, board,tests,fit.b2,fit.d32] using hmid (R.r₃ z) R.c₂
  · intro z
    simpa only [Rates.special, board,tests,fit.b3,fit.d33] using hmid (R.r₃ z) R.c₃

variable {J W U V : Type} [Fintype L] [Fintype W] [Fintype J] [Nonempty J]
    [Fintype U] [AddGroup U] [Fintype V] [AddGroup V]
    {ν : BridgePath.Law L W} {D : Source J U} {H : Twist U}
    {C : Grid L U V A B} {n : ℕ}

/-- Bound the uniform cube loss by the normalized chord price. -/
theorem uniform (hp : 0 < p) (hp' : p ≤ 1) (fit : Fits R c a b d)
    (hf : ∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p))
    (G : Geometry ν D H V) (hn : 0 < n) (good : D.Good n)
    (agree : Agrees (G.sample C) (R.tests bad)) :
    (R.board S).cubeMean C H S.unit unif ≤
      c.chord ^ 2 * ((1-p) / (p * (1-Source.beta J n))) ∧
    (R.board S).swap.cubeMean C.swap H S.unit unif ≤
      c.chord ^ 2 * ((1-p) / (p * (1-Source.beta J n))) := by
  have he := G.normalized_paths hp hp' S.ref hn good agree (R.costs S hp' fit hf)
  have eq : normalizeVec S.ξ = S.unit := by rw [normalizeVec,S.ref]; rfl
  rw [eq] at he
  exact he.2

end Roles

end

end

/-! Dinur/paper/segment.tex, eq:closed-power. Both the hybrid estimate and
the normalized chord use the same reference state extracted from the play. -/
section
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeHybrid BridgeClosed
open scoped Classical
set_option maxHeartbeats 1500000

/-- The two exceptional hybrid edges and the consistency cell have the same upper bound as
ordinary edges. -/
structure ClosedFits {X Y L : Type} (R : Roles X Y L) (x4 : X) (y4 : Y) (c : Rates)
    (a : X → ℝ) (b : Y → ℝ) (d : X → Y → ℝ) : Prop extends Fits R c a b d where
  h44 : cost (a x4) (b y4) (d x4 y4) ≤ c.ordinary
  h41 : cost (a x4) (b R.c₁) (d x4 R.c₁) ≤ c.ordinary
  h24 : cost (a R.r₂) (b y4) (d R.r₂ y4) ≤ c.ordinary

/-- All four path costs give a nonnegative chord price. -/
theorem Rates.chord_nn (c : Rates) : 0 ≤ c.chord := by
  unfold Rates.chord chordPrice Rates.ordinary Rates.corner Rates.mid Rates.special cost
  positivity

variable {X Y A B U V C : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C]
    {w m K n : ℕ} [NeZero K] {s v : ℝ} {c : Rates}
    {a : X → ℝ} {b : Y → ℝ} {d : X → Y → ℝ} {bad extra : X → Y → A → B → Bool}

/-- Closed square bound for the real affine guarantee, using only the comparison checks, the role
prices, the old game and the given binary family. -/
theorem closed_score (W : Family w K n) (hn : 0 < n) (R : Roles X Y (Labels K))
    (x4 : X) (y4 : Y) (fit : ClosedFits R x4 y4 c a b d)
    (D : Closed A B (Bits m) (Bits m) U V (Bits w) (Bits w) C)
    (G : Game (Bits m) (Bits m) U V) (grid : BinaryGrid w K A B)
    (matchG : Matches D G grid (dot w)) (hval : G.qValue ≤ v) (hv : v < 1)
    (agree : Agrees (W.charts.geometry.sample grid) (R.tests bad))
    (checks : D.hybrid.Checks (bad R.r₁ R.c₁) (bad R.r₂ R.c₂)
      (bad x4 R.c₁) (bad R.r₂ y4) (bad x4 y4))
    (h : Guarantee A B a b d bad extra s) :
    s ≤ (c.closedPrice (bias K n))^2 / (1-v + (c.closedPrice (bias K n))^2) := by
  obtain ⟨ι,κ,_,_,_,_,p,u,⟨S⟩,hs,hp,hf,_⟩ := h
  have hp₀ := (sq_nonnegative _).trans_eq S.ref
  have h11 : cost (a R.r₁) (b R.c₁) (d R.r₁ R.c₁) ≤ c.ordinary := by
    rw [fit.a1,fit.b1,fit.d11]; exact le_rfl
  have h22 : cost (a R.r₂) (b R.c₂) (d R.r₂ R.c₂) ≤ c.ordinary := by
    rw [fit.a2,fit.b2,fit.d22]; exact le_rfl
  have hb : bias K n < 1 := by
    simpa only [Source.beta, Fintype.card_fin, bias] using Source.beta_lt_one (Fin K) hn
  apply score_bound hs hp₀ hp hv
  intro hp'
  have cross := matchG.unit_cross (R.board S) hval hv.le S.unit (S.unit_sq hp')
  have hl := transfer_unit_cap S R.r₁ R.r₂ x4 R.c₁ R.c₂ y4 D.hybrid hp' hp hf checks
    fit.h44 fit.h41 h11 fit.h24 h22
  have cube := (R.uniform S hp' hp fit.toFits hf W.charts.geometry hn W.good agree).1
  simp only [Source.beta, Fintype.card_fin] at cube
  exact charge_of_cross hp' hp hb c.chord_nn cross hl cube

end

end MIPStar.GapFormal.Affine
