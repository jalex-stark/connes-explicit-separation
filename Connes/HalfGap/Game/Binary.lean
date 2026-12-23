import Connes.HalfGap.Base
import Mathlib.Data.Nat.Sqrt

section
/-! Jet, sec:jet. Integer convolution with 128-bit digits.
The retained mass tests below are two closed kernel computations. -/

namespace MIPStar.GapFormal.HalfGap.Binary
set_option maxHeartbeats 12000000

def S : ℕ := 1 <<< 60

def K : ℕ := 1 <<< 128

def mask (len : ℕ) : ℕ := (2*S-1) * (((1 <<< (128*len))-1)/(K-1))

def round (x offset len : ℕ) : ℕ :=
  (x >>> (128*offset+60)) &&& mask len

def power (x : ℕ) (offset : ℕ → ℕ) (len : ℕ → ℕ) : ℕ → ℕ
| 0 => x
| n+1 =>
  let z := power x offset len n
  round (z*z) (offset (n+1) - 2*offset n) (len (n+1))

/-- Product of the powers at a nonempty list of exponents, rounded after every step. -/
def chain (x : ℕ) (offset len : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | a, [] => power x offset len a
  | a, b::L => round (power x offset len a * chain x offset len b L) 0 ((a::b::L).map len).sum

def total (f : ℕ → ℕ) (L : List ℕ) : ℕ := (L.map f).sum

/-- Exponents of the binary digits of 2,843 after the leading one. -/
def digits : List ℕ := [8,4,3,1,0]

def good (x : ℕ) (offset len : ℕ → ℕ) (cap : ℕ) :=
  round (power x offset len 11 * chain x offset len 9 digits) 0
    (cap + 1 - (offset 11 + total offset (9::digits))) % (K - 1)

def lump (k m : ℕ) : ℕ := m <<< (k*128)

def baseA : ℕ :=
  lump 84 170354782063703884 + lump 252 763771608937915963 +
  lump 461 133577733401872781 + lump 720 85217380203354346

def aOff (n : ℕ) : ℕ := (2^n)*285 - 1800*Nat.sqrt (2^n*100)/10

def aLen (n : ℕ) : ℕ := 3600*Nat.sqrt (2^n*100)/10+1

theorem checkA : (10000000000-3668011)*S ≤ good baseA aOff aLen 841480*10000000000 := by
  decide +kernel

def baseQ : ℕ :=
  lump 1191 5326086262709646 +
  lump 1263 5326086262709646 +
  lump 1335 5326086262709646 +
  lump 1407 5326086262709646 +
  lump 1479 5326086262709646 +
  lump 1551 5326086262709646 +
  lump 1623 5326086262709646 +
  lump 1674 763771608937915963 +
  lump 1695 5326086262709646 +
  lump 1767 5326086262709646 +
  lump 1839 5326086262709646 +
  lump 1911 5326086262709646 +
  lump 1983 5326086262709646 +
  lump 2055 5326086262709646 +
  lump 2127 5326086262709646 +
  lump 2199 5326086262709646 +
  lump 2271 5326086262709646 +
  lump 2420 133577733401872781 +
  lump 3062 170354782063703884

def qOff (n : ℕ) : ℕ := (2^n)*1969 - 5300*Nat.sqrt (2^n*100)/10

def qLen (n : ℕ) : ℕ := 10600*Nat.sqrt (2^n*100)/10+1

theorem checkQ : (10000000000-3005844)*S ≤ good baseQ qOff qLen 5696192*10000000000 := by
  decide +kernel

end MIPStar.GapFormal.HalfGap.Binary
end
