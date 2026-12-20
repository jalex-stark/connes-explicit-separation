import Connes.Dinur.CountMesh
import Connes.Dinur.LumenRun

/-! Formal use of the finite mesh through f=6278. All higher counts follow
by the peak bound. The constants round the exact prices in LUMEN.md. -/
namespace MIPStar.Connes.Dinur.LumenRun
open CountLaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def total (f : ℕ) : ℝ :=
      term 6278 1 50624000000 4789330865518 f +
      term 6278 13 199094000000 6109297777621 f +
      term 6278 9 40580000000 1499627602322 f +
      term 6278 126 2194806000000 23422395638189 f +
      term 6278 64 360263000000 5386267035932 f +
      term 6278 530 27947335000000 155229269403681 f +
      term 6278 2645 43202714000000 59162294880910 f +
      term 6278 2519 426964580000000 652197891828040 f +
      term 6278 44 619139000000 11099285224775 f +
      term 6278 6 36012000000 1617136867027 f

theorem consequence {n f u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℕ} (size : f+n=6278)
    (ck : run f u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 n = true)
    (a0 : Near 6278 10000000000000000 1 f u0)
    (a1 : Near 6278 10000000000000000 13 f u1)
    (a2 : Near 6278 10000000000000000 9 f u2)
    (a3 : Near 6278 10000000000000000 126 f u3)
    (a4 : Near 6278 10000000000000000 64 f u4)
    (a5 : Near 6278 10000000000000000 530 f u5)
    (a6 : Near 6278 10000000000000000 2645 f u6)
    (a7 : Near 6278 10000000000000000 2519 f u7)
    (a8 : Near 6278 10000000000000000 44 f u8)
    (a9 : Near 6278 10000000000000000 6 f u9)
    (k : ℕ) (hk : f ≤ k) (hn : k ≤ 6278) :
    -(79542536000000:ℝ) ≤ total k := by
  induction n generalizing f u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 with
  | zero =>
      rw [run,Nat.ble_eq] at ck
      have h := ck
      have test : (f:ℝ)*(50624000000*(f+u0) +
      199094000000*(f+u1) +
      40580000000*(f+u2) +
      2194806000000*(f+u3) +
      360263000000*(f+u4) +
      27947335000000*(f+u5) +
      43202714000000*(f+u6) +
      426964580000000*(f+u7) +
      619139000000*(f+u8) +
      36012000000*(f+u9)) ≤ (795425360000000000000000000000) := by exact_mod_cast h
      unfold total
      have b0 := tail a0 (show 6278 ≤ f*1 by omega) hk hn 50624000000 4789330865518
      have b1 := tail a1 (show 6278 ≤ f*13 by omega) hk hn 199094000000 6109297777621
      have b2 := tail a2 (show 6278 ≤ f*9 by omega) hk hn 40580000000 1499627602322
      have b3 := tail a3 (show 6278 ≤ f*126 by omega) hk hn 2194806000000 23422395638189
      have b4 := tail a4 (show 6278 ≤ f*64 by omega) hk hn 360263000000 5386267035932
      have b5 := tail a5 (show 6278 ≤ f*530 by omega) hk hn 27947335000000 155229269403681
      have b6 := tail a6 (show 6278 ≤ f*2645 by omega) hk hn 43202714000000 59162294880910
      have b7 := tail a7 (show 6278 ≤ f*2519 by omega) hk hn 426964580000000 652197891828040
      have b8 := tail a8 (show 6278 ≤ f*44 by omega) hk hn 619139000000 11099285224775
      have b9 := tail a9 (show 6278 ≤ f*6 by omega) hk hn 36012000000 1617136867027
      norm_num only [Nat.cast_ofNat] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      linarith only [test,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
  | succ n ih =>
    rw [run,Bool.and_eq_true,Nat.ble_eq] at ck
    obtain ⟨h,hnext⟩ := ck
    rcases hk.eq_or_lt with heq|hlt
    · subst k
      have test : (f:ℝ)*(50624000000*(f+u0) +
      199094000000*(f+u1) +
      40580000000*(f+u2) +
      2194806000000*(f+u3) +
      360263000000*(f+u4) +
      27947335000000*(f+u5) +
      43202714000000*(f+u6) +
      426964580000000*(f+u7) +
      619139000000*(f+u8) +
      36012000000*(f+u9)) ≤ (795425360000000000000000000000 +
      4789330865518*u0 +
      6109297777621*u1 +
      1499627602322*u2 +
      23422395638189*u3 +
      5386267035932*u4 +
      155229269403681*u5 +
      59162294880910*u6 +
      652197891828040*u7 +
      11099285224775*u8 +
      1617136867027*u9) := by exact_mod_cast h
      unfold total
      have b0 := lower a0 50624000000 4789330865518
      have b1 := lower a1 199094000000 6109297777621
      have b2 := lower a2 40580000000 1499627602322
      have b3 := lower a3 2194806000000 23422395638189
      have b4 := lower a4 360263000000 5386267035932
      have b5 := lower a5 27947335000000 155229269403681
      have b6 := lower a6 43202714000000 59162294880910
      have b7 := lower a7 426964580000000 652197891828040
      have b8 := lower a8 619139000000 11099285224775
      have b9 := lower a9 36012000000 1617136867027
      norm_num only [Nat.cast_ofNat] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      linarith only [test,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
    · have hlt : f < 6278 := by omega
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
        (advance hlt a9)
        (by omega)

theorem certificate (k : ℕ) (hk : 0 < k) (hn : k ≤ 6278) :
    -(79542536000000:ℝ) ≤ total k :=
  consequence (by decide : 1+6277=6278) checkLumenRun
    (advance (by decide : 0 < 6278) (initial (by decide : 1 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 13 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 9 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 126 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 64 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 530 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 2645 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 2519 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 44 ≤ 6278) 10000000000000000))
    (advance (by decide : 0 < 6278) (initial (by decide : 6 ≤ 6278) 10000000000000000))
    k hk hn

#print axioms consequence
#print axioms certificate
end
end MIPStar.Connes.Dinur.LumenRun
