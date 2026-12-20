import Connes.Dinur.CountMesh
import Connes.Dinur.BeamRun

/-! Formal use of the finite mesh through f=5852. All higher counts follow
by the peak bound. The constants round the exact prices in BEAM.md. -/
namespace MIPStar.Connes.Dinur.BeamRun
open CountLaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def total (f : ℕ) : ℝ :=
      term 5852 60 914382000000 13675839926781 f +
      term 5852 17 258494000000 6601848014332 f +
      term 5852 129 1987740000000 21121523912568 f +
      term 5852 7 109738000000 4214379270489 f +
      term 5852 493 27884744000000 154984296820405 f +
      term 5852 2462 37443908000000 51249515135841 f +
      term 5852 2345 432775250000000 660713554209096 f +
      term 5852 41 230796000000 4139294478699 f +
      term 5852 1 53745000000 4694568784038 f

theorem consequence {n f u0 u1 u2 u3 u4 u5 u6 u7 u8 : ℕ} (size : f+n=5852)
    (ck : run f u0 u1 u2 u3 u4 u5 u6 u7 u8 n = true)
    (a0 : Near 5852 10000000000000000 60 f u0)
    (a1 : Near 5852 10000000000000000 17 f u1)
    (a2 : Near 5852 10000000000000000 129 f u2)
    (a3 : Near 5852 10000000000000000 7 f u3)
    (a4 : Near 5852 10000000000000000 493 f u4)
    (a5 : Near 5852 10000000000000000 2462 f u5)
    (a6 : Near 5852 10000000000000000 2345 f u6)
    (a7 : Near 5852 10000000000000000 41 f u7)
    (a8 : Near 5852 10000000000000000 1 f u8)
    (k : ℕ) (hk : f ≤ k) (hn : k ≤ 5852) :
    -(80064683000000:ℝ) ≤ total k := by
  induction n generalizing f u0 u1 u2 u3 u4 u5 u6 u7 u8 with
  | zero =>
      rw [run,Nat.ble_eq] at ck
      have h := ck
      have test : (f:ℝ)*(914382000000*(f+u0) +
      258494000000*(f+u1) +
      1987740000000*(f+u2) +
      109738000000*(f+u3) +
      27884744000000*(f+u4) +
      37443908000000*(f+u5) +
      432775250000000*(f+u6) +
      230796000000*(f+u7) +
      53745000000*(f+u8)) ≤ (800646830000000000000000000000) := by exact_mod_cast h
      unfold total
      have b0 := tail a0 (show 5852 ≤ f*60 by omega) hk hn 914382000000 13675839926781
      have b1 := tail a1 (show 5852 ≤ f*17 by omega) hk hn 258494000000 6601848014332
      have b2 := tail a2 (show 5852 ≤ f*129 by omega) hk hn 1987740000000 21121523912568
      have b3 := tail a3 (show 5852 ≤ f*7 by omega) hk hn 109738000000 4214379270489
      have b4 := tail a4 (show 5852 ≤ f*493 by omega) hk hn 27884744000000 154984296820405
      have b5 := tail a5 (show 5852 ≤ f*2462 by omega) hk hn 37443908000000 51249515135841
      have b6 := tail a6 (show 5852 ≤ f*2345 by omega) hk hn 432775250000000 660713554209096
      have b7 := tail a7 (show 5852 ≤ f*41 by omega) hk hn 230796000000 4139294478699
      have b8 := tail a8 (show 5852 ≤ f*1 by omega) hk hn 53745000000 4694568784038
      norm_num only [Nat.cast_ofNat] at b0 b1 b2 b3 b4 b5 b6 b7 b8
      linarith only [test,b0,b1,b2,b3,b4,b5,b6,b7,b8]
  | succ n ih =>
    rw [run,Bool.and_eq_true,Nat.ble_eq] at ck
    obtain ⟨h,hnext⟩ := ck
    rcases hk.eq_or_lt with heq|hlt
    · subst k
      have test : (f:ℝ)*(914382000000*(f+u0) +
      258494000000*(f+u1) +
      1987740000000*(f+u2) +
      109738000000*(f+u3) +
      27884744000000*(f+u4) +
      37443908000000*(f+u5) +
      432775250000000*(f+u6) +
      230796000000*(f+u7) +
      53745000000*(f+u8)) ≤ (800646830000000000000000000000 +
      13675839926781*u0 +
      6601848014332*u1 +
      21121523912568*u2 +
      4214379270489*u3 +
      154984296820405*u4 +
      51249515135841*u5 +
      660713554209096*u6 +
      4139294478699*u7 +
      4694568784038*u8) := by exact_mod_cast h
      unfold total
      have b0 := lower a0 914382000000 13675839926781
      have b1 := lower a1 258494000000 6601848014332
      have b2 := lower a2 1987740000000 21121523912568
      have b3 := lower a3 109738000000 4214379270489
      have b4 := lower a4 27884744000000 154984296820405
      have b5 := lower a5 37443908000000 51249515135841
      have b6 := lower a6 432775250000000 660713554209096
      have b7 := lower a7 230796000000 4139294478699
      have b8 := lower a8 53745000000 4694568784038
      norm_num only [Nat.cast_ofNat] at b0 b1 b2 b3 b4 b5 b6 b7 b8
      linarith only [test,b0,b1,b2,b3,b4,b5,b6,b7,b8]
    · have hlt : f < 5852 := by omega
      exact ih (f:=f+1) (by omega) hnext
        (advance hlt a0)
        (advance hlt a1)
        (advance hlt a2)
        (advance hlt a3)
        (advance hlt a4)
        (advance hlt a5)
        (advance hlt a6)
        (advance hlt a7)
        (advance hlt a8)
        (by omega)

theorem certificate (k : ℕ) (hk : 0 < k) (hn : k ≤ 5852) :
    -(80064683000000:ℝ) ≤ total k :=
  consequence (by decide : 1+5851=5852) checkBeamRun
    (advance (by decide : 0 < 5852) (initial (by decide : 60 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 17 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 129 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 7 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 493 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 2462 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 2345 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 41 ≤ 5852) 10000000000000000))
    (advance (by decide : 0 < 5852) (initial (by decide : 1 ≤ 5852) 10000000000000000))
    k hk hn

#print axioms consequence
#print axioms certificate
end
end MIPStar.Connes.Dinur.BeamRun
