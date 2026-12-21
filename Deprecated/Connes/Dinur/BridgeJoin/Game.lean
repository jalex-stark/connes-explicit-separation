import Connes.Dinur.BridgeJoin.Game
import Deprecated.Connes.Dinur.BridgeJoin.Charge

/-! Declarations formerly in `Connes.Dinur.BridgeJoin.Game` that no main theorem uses. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Instantiate the finite model and the game-value definition in the
host project. The comparison law may be arbitrary with nonzero mass. -/

variable {X Y A B U V : Type} [Fintype A] [Fintype B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {p : ℝ} {α : X → ℝ} {β : Y → ℝ} {m : X → Y → A → B → ℝ}
  (T : Transfer U V p α β m)

theorem Transfer.projective (hp : 0 < p) : (T.strategy hp).IsProjective :=
  ⟨fun x a => (T.P x).proj a, fun y b => (T.Q y).proj b⟩

variable [Fintype X] [Fintype Y] (G : Game X Y A B)

end MIPStar.Connes.Dinur.BridgeJoin
