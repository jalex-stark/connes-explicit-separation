import Connes.CrownCycle

/-! SQUARES §5 and FINITE2 (1). Decode the 41 equations into the 17 unsigned
inputs on four chosen unitaries, and transfer the final negative sign. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ConnesCrown AltPort

noncomputable section
variable {d : ℕ}

/-- Four unitaries to which we apply the finite geometric estimate. -/
structure Base (d : ℕ) where
  a : UnitaryMatrix d
  r : UnitaryMatrix d
  t : UnitaryMatrix d
  y : UnitaryMatrix d

namespace Base

variable (B : Base d)

def b := ad B.y B.a
def c := ad B.y B.b
def z := B.y^3
def d1 := ad B.r B.c
def e := ad B.r⁻¹ B.c
def u := ad B.r B.t
def v := ad B.r⁻¹ B.t
def p := ck B.t B.u
def q := ck B.u B.v
def l := ad B.t B.z
def g := ad B.d1 B.l

/-- The separate centralities used in FINITE2 (1). -/
structure Inputs (ε : ℝ) : Prop where
  order : Near ε (B.a^19) 1
  cycle : Near ε (B.r^3) 1
  ra : Near ε (ck B.r B.a) 1
  rb : Near ε (ck B.r B.b) 1
  cd : Near ε (ck B.c B.d1) 1
  za : Near ε (ck B.z B.a) 1
  zr : Near ε (ck B.z B.r) 1
  na : Near ε (ck (ck B.a B.b) B.a) 1
  nb : Near ε (ck (ck B.a B.b) B.b) 1
  tp : Near ε (ck B.t B.p) 1
  up : Near ε (ck B.u B.p) 1
  qp : Near ε (ck B.q B.p) B.u
  ta : Near ε (ck B.t B.a) 1
  tb : Near ε (ck B.t B.b) 1
  tc : Near ε (ck B.t B.c) 1
  te : Near ε (ck B.t B.e) 1
  move : Near ε (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))

/-- The backward rotation is controlled by the cube centrality alone. -/
theorem back {ε : ℝ} (h : Near ε (ck B.z B.a) 1) :
    Near ε B.c (ad B.y⁻¹ B.a) := by
  apply Near.ad_inv.mp
  rw [show ad B.y B.c = ad B.z B.a by
    simp only [c, b, z, ad, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]]
  exact Near.ad_self.mpr (Near.ck_one.mp h)

/-- Explicit tuple on which the five-factor estimate is applied. -/
def H : Fin 5 → UnitaryMatrix d := ![B.a, B.b, B.c, B.d1, B.e]

/-- Concatenated tuple. Here r is the rotation and t,u,v are positive shears. -/
def G : Fin 9 → UnitaryMatrix d :=
  ![B.a, B.b, B.c, B.d1, B.e, B.r, B.t, B.u, B.v]

/-- Entry order 12,13,21,23,31,32 in the shear certificate. -/
def shears : Fin 6 → UnitaryMatrix d :=
  ![B.t, B.p, B.q, B.u, B.v, ck B.v B.t]

end Base

/-- The letters retained literally from the circuit. -/
def first (X : Fin 27 → UnitaryMatrix d) : Base d := ⟨X 0,X 1,X 2,X 3⟩

variable {X : Fin 27 → UnitaryMatrix d} {ε : ℝ}

namespace Rows

variable (h : Rows (Near ε) X (-1))
include h

end Rows

end
end MIPStar.Connes.Crown
