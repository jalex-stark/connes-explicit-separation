import Connes.GapFormal.MenuCost
import Connes.GapFormal.TrialWitness

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. Conditional bridge
from single-exposure estimates to the actual finite description. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X] [Fintype D] [Nonempty X] [Nonempty D]
  {J : Type} [Fintype J] {m : Menu X} {V : X → X → D → D → Bool}
open SecantRun Image

/-- sec:scaleprice. Turn the three simultaneous estimates into an uncapped trial with the
physical marginal. -/
theorem Menu.from_estimates_trial (v : m.Valid) (o : m.Rational) (c : Codec widths X D)
    (f : m.Profile c.kind) (cmp : Comparison (m.physical V)) (mirror : Mirrors V)
    (seen : Visible (m.physical V) c c) (price : Fin 3 → J → Penalty)
    (est : ∀ i, m.Estimate V (rowSigns i).1.le (price i) (rates i) (prices i)) :
    HasTrial := by
  let t := Menu.slot v o c f cmp mirror seen
  exact ⟨X,D,_,_,m.physical V,c,inferInstance,t,
    scaled_power t.nz t.comparison (fun i => Menu.inspected v f.typed i (est i))⟩

/-- Each price family is finite and chosen before looking at the strategies. The two caps give
both the binary length and the byte-padded length (sec:scaleprice). -/
theorem Menu.from_estimates (v : m.Valid) (o : m.Rational) (c : Codec widths X D)
    (f : m.Profile c.kind) (cmp : Comparison (m.physical V)) (mirror : Mirrors V)
    (seen : Visible (m.physical V) c c) (price : Fin 3 → J → Penalty)
    (est : ∀ i, m.Estimate V (rowSigns i).1.le (price i) (rates i) (prices i)) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (Menu.from_estimates_trial v o c f cmp mirror seen price est)

#print axioms Menu.from_estimates_trial
#print axioms Menu.from_estimates
end MIPStar.GapFormal.ScalePrice
