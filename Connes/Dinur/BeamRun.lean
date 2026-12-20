import Connes.Dinur.CountDual

/-! The integer recurrence for the common-count dual. Its last comparison
drops all favorable constant terms to control the remaining tail. -/
namespace MIPStar.Connes.Dinur.BeamRun
set_option maxHeartbeats 24000000
set_option maxRecDepth 96000
def run (f u0 u1 u2 u3 u4 u5 u6 u7 u8 : ℕ) : ℕ → Bool
  | 0 => Nat.ble (f*(914382000000*(f+u0) +
       258494000000*(f+u1) +
       1987740000000*(f+u2) +
       109738000000*(f+u3) +
       27884744000000*(f+u4) +
       37443908000000*(f+u5) +
       432775250000000*(f+u6) +
       230796000000*(f+u7) +
       53745000000*(f+u8))) 800646830000000000000000000000
  | k+1 => Nat.ble (f*(914382000000*(f+u0) +
       258494000000*(f+u1) +
       1987740000000*(f+u2) +
       109738000000*(f+u3) +
       27884744000000*(f+u4) +
       37443908000000*(f+u5) +
       432775250000000*(f+u6) +
       230796000000*(f+u7) +
       53745000000*(f+u8))) (800646830000000000000000000000 +
       13675839926781*u0 +
       6601848014332*u1 +
       21121523912568*u2 +
       4214379270489*u3 +
       154984296820405*u4 +
       51249515135841*u5 +
       660713554209096*u6 +
       4139294478699*u7 +
       4694568784038*u8) &&
    (let t := 5852-f
     run (f+1)
    (u0*(t-60)/t)
    (u1*(t-17)/t)
    (u2*(t-129)/t)
    (u3*(t-7)/t)
    (u4*(t-493)/t)
    (u5*(t-2462)/t)
    (u6*(t-2345)/t)
    (u7*(t-41)/t)
    (u8*(t-1)/t)
    k)

theorem checkBeamRun : run 1 9897470950102529 9970950102529049 9779562542720437 9988038277511961 9157552973342447 5792891319207108 5992822966507177 9929938482570061 9998291182501708 5851 = true := by
  decide +kernel
#print axioms checkBeamRun
end MIPStar.Connes.Dinur.BeamRun
