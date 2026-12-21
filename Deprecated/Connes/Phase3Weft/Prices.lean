import Connes.Phase3Weft.Recover
import Deprecated.Connes.Phase3Gap.Radius

/-! Specialize the generic moved-row conversion to the two radius readings. -/
namespace MIPStar.Connes.Phase3Weft
open Square Crown Weft
variable {l t : ℕ}

theorem braidRows {s : Layout 51 l t} (g : s.Valid Braid.Frame.table) :
    Forces (s.board Braid.Frame.table) 13 :=
  forces (a:=27) g (by decide) Phase3Gap.Radius.first

theorem saberRows {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 33 :=
  forces (a:=47) g (by decide) Phase3Gap.Radius.fromSaber

#print axioms braidRows
#print axioms saberRows
end MIPStar.Connes.Phase3Weft
