import Connes.Phase3Small.Weighted
import Connes.Phase3Small.PublicBases
import Connes.Phase3Small.NewBases

/-! The original and compressed games with weighted transport.
The first specialization retains arbitrary Weft and witness bounds. -/
namespace MIPStar.Connes.Phase3Small.Weighted
open Crown
set_option maxRecDepth 16384
set_option maxHeartbeats 350000

variable {r b : ℕ}

private theorem transport {g : CGame} {l t n m : ℕ}
    (v : Duo.Result g l t n) (e : n = m) : Duo.Result g l t m := e ▸ v

theorem paper_of (f : Weft.Forces Weft.Equal.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Double.First.small 61 58 (2*r+2*b+74) := by
  refine transport (old (v:=Double.First.w) (p:=Double.First.p) (o:=Weft.Equal.board) (b:=b) (r:=r) (l:=61) (t:=58)
    Choices.First.spec Double.First.layout f h Double.First.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem paper_at (h : ¬ Witness (tiny r)) : Duo.Result Double.First.small 61 58 (2*r+142) := by
  exact transport (paper_of (b:=34) (r:=r) Weft.Equal.forces h) (by omega)

theorem paper : Duo.Result Double.First.small 61 58 526 := paper_at (r:=192) Carry.no

#print axioms paper
theorem balanced_of (f : Weft.Forces Shard.Base.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Shard.Borrow.small 58 58 (2*r+2*b+74) := by
  refine transport (shard (v:=Shard.Borrow.w) (s:=Shard.Borrow.sheet) (o:=Shard.Base.board) (b:=b) (r:=r) (l:=58) (t:=58)
    Choices.Borrow.spec Shard.Borrow.layout f h Shard.Borrow.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem balanced_at (h : ¬ Witness (tiny r)) : Duo.Result Shard.Borrow.small 58 58 (2*r+142) := by
  exact transport (balanced_of (b:=34) (r:=r) Shard.Base.forces h) (by omega)

theorem balanced : Duo.Result Shard.Borrow.small 58 58 526 := balanced_at (r:=192) Carry.no

#print axioms balanced
theorem saber_of (f : Weft.Forces Saber.Balance.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Shard.SaberCase.small 58 55 (2*r+2*b+74) := by
  refine transport (shard (v:=Shard.SaberCase.w) (s:=Shard.SaberCase.sheet) (o:=Saber.Balance.board) (b:=b) (r:=r) (l:=58) (t:=55)
    Choices.SaberCase.spec Shard.SaberCase.layout f h Shard.SaberCase.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem saber_at (h : ¬ Witness (tiny r)) : Duo.Result Shard.SaberCase.small 58 55 (2*r+192) := by
  exact transport (saber_of (b:=59) (r:=r) Saber.Balance.forces h) (by omega)

theorem saber : Duo.Result Shard.SaberCase.small 58 55 576 := saber_at (r:=192) Carry.no

#print axioms saber
theorem trade_of (f : Weft.Forces Saber.Balance.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Tradeoff.Shard55.small 58 55 (2*r+2*b+74) := by
  refine transport (shard (v:=Shard.Borrow.w) (s:=Tradeoff.Shard55.sheet) (o:=Saber.Balance.board) (b:=b) (r:=r) (l:=58) (t:=55)
    Choices.Borrow.spec Tradeoff.Shard55.layout f h Tradeoff.Shard55.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem trade_at (h : ¬ Witness (tiny r)) : Duo.Result Tradeoff.Shard55.small 58 55 (2*r+192) := by
  exact transport (trade_of (b:=59) (r:=r) Saber.Balance.forces h) (by omega)

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 576 := trade_at (r:=192) Carry.no

#print axioms trade
theorem half_of (f : Weft.Forces Saber.Balance.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Half.small 57 55 (2*r+2*b+74) := by
  refine transport (code (w:=Half.frame) (e:=Half.enc) (s:=Half.sheet) (o:=Saber.Balance.board) (b:=b) (r:=r) (l:=57) (t:=55)
    Choices.Half.spec Half.layout f h Half.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem half_at (h : ¬ Witness (tiny r)) : Duo.Result Half.small 57 55 (2*r+192) := by
  exact transport (half_of (b:=59) (r:=r) Saber.Balance.forces h) (by omega)

theorem half : Duo.Result Half.small 57 55 576 := half_at (r:=192) Carry.no

#print axioms half
theorem foil_of (f : Weft.Forces Saber.Balance.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Foil.small 57 53 (2*r+2*b+75) := by
  refine transport (code (w:=Foil.frame) (e:=Foil.enc) (s:=Foil.sheet) (o:=Saber.Balance.board) (b:=b) (r:=r) (l:=57) (t:=53)
    Choices.Foil.spec Foil.layout f h Foil.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem foil_at (h : ¬ Witness (tiny r)) : Duo.Result Foil.small 57 53 (2*r+193) := by
  exact transport (foil_of (b:=59) (r:=r) Saber.Balance.forces h) (by omega)

theorem foil : Duo.Result Foil.small 57 53 577 := foil_at (r:=192) Carry.no

#print axioms foil
theorem knot_of (f : Weft.Forces KnotPayload.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Knot.small 56 56 (2*r+2*b+74) := by
  refine transport (code (w:=Knot.frame) (e:=Knot.enc) (s:=Knot.sheet) (o:=KnotPayload.board) (b:=b) (r:=r) (l:=56) (t:=56)
    Choices.Knot.spec Knot.layout f h Knot.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem knot_at (h : ¬ Witness (tiny r)) : Duo.Result Knot.small 56 56 (2*r+142) := by
  exact transport (knot_of (b:=34) (r:=r) KnotPayload.forces h) (by omega)

theorem knot : Duo.Result Knot.small 56 56 526 := knot_at (r:=192) Carry.no

#print axioms knot
theorem bend_of (f : Weft.Forces BendPayload.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Bend.small 52 55 (2*r+2*b+74) := by
  refine transport (code (w:=Bend.frame) (e:=Bend.enc) (s:=Bend.sheet) (o:=BendPayload.board) (b:=b) (r:=r) (l:=52) (t:=55)
    Choices.Bend.spec Bend.layout f h Bend.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem bend_at (h : ¬ Witness (tiny r)) : Duo.Result Bend.small 52 55 (2*r+192) := by
  exact transport (bend_of (b:=59) (r:=r) BendPayload.forces h) (by omega)

theorem bend : Duo.Result Bend.small 52 55 576 := bend_at (r:=192) Carry.no

#print axioms bend
theorem cord_of (f : Weft.Forces CordPayload.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Cord.small 54 55 (2*r+2*b+75) := by
  refine transport (code (w:=Cord.frame) (e:=Cord.enc) (s:=Cord.sheet) (o:=CordPayload.board) (b:=b) (r:=r) (l:=54) (t:=55)
    Choices.Cord.spec Cord.layout f h Cord.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem cord_at (h : ¬ Witness (tiny r)) : Duo.Result Cord.small 54 55 (2*r+143) := by
  exact transport (cord_of (b:=34) (r:=r) CordPayload.forces h) (by omega)

theorem cord : Duo.Result Cord.small 54 55 527 := cord_at (r:=192) Carry.no

#print axioms cord
theorem reed_of (f : Weft.Forces ReedPayload.board b) (h : ¬ Witness (tiny r)) :
    Duo.Result Reed.small 54 53 (2*r+2*b+75) := by
  refine transport (code (w:=Reed.frame) (e:=Reed.enc) (s:=Reed.sheet) (o:=ReedPayload.board) (b:=b) (r:=r) (l:=54) (t:=53)
    Choices.Reed.spec Reed.layout f h Reed.wins) ?_
  simp only [bits,budget,reserve,precision]
  omega

theorem reed_at (h : ¬ Witness (tiny r)) : Duo.Result Reed.small 54 53 (2*r+143) := by
  exact transport (reed_of (b:=34) (r:=r) ReedPayload.forces h) (by omega)

theorem reed : Duo.Result Reed.small 54 53 527 := reed_at (r:=192) Carry.no

#print axioms reed
end MIPStar.Connes.Phase3Small.Weighted
