import Connes.Dinur.CountDual

/-! The integer recurrence for the common-count dual. Its last comparison
drops all favorable constant terms to control the remaining tail. -/
namespace MIPStar.Connes.Dinur.LumenRun
set_option maxHeartbeats 24000000
set_option maxRecDepth 96000
def run (f u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℕ) : ℕ → Bool
  | 0 => Nat.ble (f*(50624000000*(f+u0) +
       199094000000*(f+u1) +
       40580000000*(f+u2) +
       2194806000000*(f+u3) +
       360263000000*(f+u4) +
       27947335000000*(f+u5) +
       43202714000000*(f+u6) +
       426964580000000*(f+u7) +
       619139000000*(f+u8) +
       36012000000*(f+u9))) 795425360000000000000000000000
  | k+1 => Nat.ble (f*(50624000000*(f+u0) +
       199094000000*(f+u1) +
       40580000000*(f+u2) +
       2194806000000*(f+u3) +
       360263000000*(f+u4) +
       27947335000000*(f+u5) +
       43202714000000*(f+u6) +
       426964580000000*(f+u7) +
       619139000000*(f+u8) +
       36012000000*(f+u9))) (795425360000000000000000000000 +
       4789330865518*u0 +
       6109297777621*u1 +
       1499627602322*u2 +
       23422395638189*u3 +
       5386267035932*u4 +
       155229269403681*u5 +
       59162294880910*u6 +
       652197891828040*u7 +
       11099285224775*u8 +
       1617136867027*u9) &&
    (let t := 6278-f
     run (f+1)
    (u0*(t-1)/t)
    (u1*(t-13)/t)
    (u2*(t-9)/t)
    (u3*(t-126)/t)
    (u4*(t-64)/t)
    (u5*(t-530)/t)
    (u6*(t-2645)/t)
    (u7*(t-2519)/t)
    (u8*(t-44)/t)
    (u9*(t-6)/t)
    k)

theorem checkLumenRun : run 1 9998407136030582 9979292768397578 9985664224275246 9799299139853456 9898056705957311 9155782096208983 5786874800892003 5987575661038547 9929913985345651 9990442816183497 6277 = true := by
  decide +kernel
#print axioms checkLumenRun
end MIPStar.Connes.Dinur.LumenRun
