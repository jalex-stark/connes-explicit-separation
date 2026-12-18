module

public import Connes.WirePins

@[expose] public section
/-! RELAY §3. The equality guarantee includes the zero-weight pairs.
The first magic row carries a binary comparison of known weight. -/
namespace MIPStar.Connes.Relay

open Square
open Win hiding K size
variable {n m l : ℕ} {c : Board n m} {s : Plan n l}

open scoped Classical

def bit (x : Bool) : I := if x then 2 else 0

end MIPStar.Connes.Relay
