import Connes.Dinur.BridgeJoin.Unit
import Connes.GapFormal.Budget
import Connes.Dinur.BridgeJoin.Guarantee
import Connes.Dinur.BridgePath.Normalize

/-! segment.tex, sec:segment. Apply both paths to the measurements and all three vectors supplied
by the extraction. No premises about the operator norms of individual edges or of state changes
remain. -/

/- Adapted from the draft Dinur/BridgeJoin/Segment.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgePath
open scoped MatrixOrder
set_option maxHeartbeats 2000000

/-- Assign ordinary and label-dependent row prompts and the three columns (sec:segment). -/
structure Roles (X Y L : Type) where
  r₁ : X
  r₂ : X
  r₃ : L → X
  c₁ : Y
  c₂ : Y
  c₃ : Y

variable {X Y L : Type} (R : Roles X Y L)

/-- Match local and joint coefficients to their roles at every relevant cell (sec:segment). -/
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

/-- Restrict the extracted measurements to the square's roles (sec:segment). -/
def board : Board L A B ι κ :=
  ⟨S.P R.r₁,S.P R.r₂,fun z => S.P (R.r₃ z),S.Q R.c₁,S.Q R.c₂,S.Q R.c₃⟩

/-- Read the failure predicates at the corresponding cells of the board (sec:segment). -/
def tests (bad : X → Y → A → B → Bool) : Tests L A B :=
  ⟨bad R.r₁ R.c₁, bad R.r₁ R.c₂, bad R.r₁ R.c₃,
   bad R.r₂ R.c₁, bad R.r₂ R.c₂, bad R.r₂ R.c₃,
   fun z => bad (R.r₃ z) R.c₁, fun z => bad (R.r₃ z) R.c₂, fun z => bad (R.r₃ z) R.c₃⟩

variable {bad : X → Y → A → B → Bool}

/-- Derive both path bounds from the same extracted measurements and vectors (sec:segment). -/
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

/-- Bound the uniform cube loss by the normalized chord price (sec:segment). -/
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

#print axioms costs
#print axioms uniform
end Roles
end MIPStar.GapFormal.Affine
