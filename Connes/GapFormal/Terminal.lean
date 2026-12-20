import Connes.GapFormal.Views
import Connes.GapFormal.TerminalScore

/-! Dinur/paper/data.tex. The concrete three-role trial uses two local
answers, ordered by the other player's first two possible roles. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath BridgeJoin
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {m K n : ℕ} {U V : Type}

/-- Full pair of character outcomes and the two old answers needed by this prompt
(sec:usesquare). -/
abbrev FinalOut (m : ℕ) (U : Type) := Pair m × U × U

/-- The left input to cell 11 is b, to 12 is a, to 21 is d and to 22 is c (sec:usesquare). -/
def dataLeft (s : Pair m) (col : Bool) := if col then s.1 else s.2

/-- The right input to 11 and 12 is the second string. Cells 21 and 22 use the first string
(sec:usesquare). -/
def dataRight (s : Pair m) (row : Bool) := if row then s.1 else s.2

/-- Select the component of the terminal reply indexed by the opposite ordinary role
(sec:usesquare). -/
def pick (a : U × U) (i : Bool) : U := if i then a.2 else a.1

variable (old : Bits m → Bits m → U → V → Bool)

/-- Extra data tests without the character comparison (sec:usesquare). -/
def dataTrial : Trial (Row Empty (Labels K)) (Col Empty) (FinalOut m U) (FinalOut m V) Unit where
  left _ _ _ := ()
  right _ _ _ := ()
  extra x y a b := match x, y with
    | .inl (.inl i), .inr j =>
      old (dataLeft a.1 j) (dataRight b.1 i) (pick a.2 j) (pick b.2 i)
    | _, _ => true

variable [NeZero K] (W : Family m K n)

/-- Full deterministic terminal trial, including all data tests (sec:usesquare). -/
def terminalTrial := refineSquare W Prod.fst Prod.fst (dataTrial old)

variable [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
/-- Uniformity of the old inputs in every step of the schedule (sec:usesquare). -/
theorem uniform_law (x y : Bits m) : (freeGame old).μ x y = unif x * unif y := by
  rw [Game.μ,free_total,div_one]
  rfl

/-- Match the four concrete cells to the old-value test (sec:usesquare). -/
def terminalData :
    DataChecks (freeGame old) Prod.fst Prod.fst
      ((terminalTrial old W).extra r1 c1) ((terminalTrial old W).extra r1 c2)
      ((terminalTrial old W).extra r2 c1) ((terminalTrial old W).extra r2 c2) :=
  ⟨fun a => a.2.1,fun a => a.2.2,fun a => a.2.1,fun a => a.2.2,
    fun b => b.2.1,fun b => b.2.1,fun b => b.2.2,fun b => b.2.2,rfl,rfl,rfl,rfl⟩

variable {b h j r t : ℕ} {v : ℝ}

/-- Actual game score bound for the last row, before choosing a finite code (sec:usesquare). -/
theorem terminal_prices (hn : 0 < n) (hq : (freeGame old).qValue ≤ v)
    (hv : 0 ≤ v) (hu : v ≤ 0.000317)
    (hc : (Rates.bits b b h j r 2 t 1).endPrice (bias K n) v ≤ 0.964607) :
    Prices b h j r 2 (depth t r) (depth 1 2) (terminalTrial old W) 0.495 := by
  intro s hs
  rcases le_or_gt s 0 with he|he
  · exact he.trans (by norm_num)
  obtain ⟨p,hsp,hp,hb⟩ := terminal_score W hn (roles Empty (Labels K))
    (fit _ _ _ _ _ _ _ _) Prod.fst Prod.fst (freeGame old) hq (uniform_law old) hv
    (hu.trans_lt (by norm_num)) (view_agrees W _ _ (dataTrial old)) (terminalData old W) hs he
  exact (terminal_cap he hsp hp hv hc hu hb).le

#print axioms uniform_law
#print axioms terminalData
#print axioms terminal_prices
end MIPStar.GapFormal.Affine
