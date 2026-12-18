module

public import Connes.CrownEnergy

@[expose] public section
/-! A corner of the nine-generator compressor tuple. The three lamps
a, b, c are literal unitaries. The auxiliary z only occurs in the coarse
relations and the final negative test. -/

namespace MIPStar.Connes.Weighted

open ConnesSeven Crown ThomGame.Analysis

noncomputable section

structure Six (d : ℕ) where
  a : UnitaryMatrix d
  b : UnitaryMatrix d
  c : UnitaryMatrix d
  r : UnitaryMatrix d
  t : UnitaryMatrix d
  z : UnitaryMatrix d

namespace Six

variable {d : ℕ} (B : Six d)

def d1 := ad B.r B.c
def e := ad B.r⁻¹ B.c
def u := ad B.r B.t
def v := ad B.r⁻¹ B.t
def p := ck B.t B.u
def q := ck B.u B.v
def l := ad B.t B.z
def g := ad B.d1 B.l

def H : Fin 5 → UnitaryMatrix d := ![B.a, B.b, B.c, B.d1, B.e]

def G : Fin 9 → UnitaryMatrix d :=
  ![B.a, B.b, B.c, B.d1, B.e, B.r, B.t, B.u, B.v]

def shears : Fin 6 → UnitaryMatrix d :=
  ![B.t, B.p, B.q, B.u, B.v, ck B.v B.t]

def powers (w : Fin 95) :=
  B.H (Crown.Base.index.symm w).1 ^ (Crown.Base.index.symm w).2.val

def Small (X : CMatrix d) (s : ℝ) := ∀ i, disp (B.H i) X ≤ s

/-- Only the high-precision tests entering the two heat operators. -/
structure Strong (δ : ℝ) : Prop where
  oa : Near δ (B.a^19) 1
  ob : Near δ (B.b^19) 1
  oc : Near δ (B.c^19) 1
  cycle : Near δ (B.r^3) 1
  ra : Near δ (ck B.r B.a) 1
  rb : Near δ (ck B.r B.b) 1
  cd : Near δ (ck B.c B.d1) 1
  na : Near δ (ck (ck B.a B.b) B.a) 1
  nb : Near δ (ck (ck B.a B.b) B.b) 1
  ca : Near δ (ck (ck B.c B.a) B.a) 1
  cc : Near δ (ck (ck B.c B.a) B.c) 1
  bc : Near δ (ck (ck B.b B.c) B.c) 1
  bb : Near δ (ck (ck B.b B.c) B.b) 1
  tp : Near δ (ck B.t B.p) 1
  up : Near δ (ck B.u B.p) 1
  qp : Near δ (ck B.q B.p) B.u
  ta : Near δ (ck B.t B.a) 1
  tb : Near δ (ck B.t B.b) 1
  tc : Near δ (ck B.t B.c) 1
  te : Near δ (ck B.t B.e) 1
  move : Near δ (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))

/-- These tests also make sense after padding by identities. -/
structure Unsigned (δ η : ℝ) : Prop extends B.Strong δ where
  za : Near η (ck B.z B.a) 1
  zb : Near η (ck B.z B.b) 1
  zc : Near η (ck B.z B.c) 1
  zr : Near η (ck B.z B.r) 1

/-- The actual corner also carries the marked negative constraint. -/
structure Inputs (δ η : ℝ) : Prop extends B.Unsigned δ η where
  bad : Near η (ck B.g B.l) (-1)

end Six

def initial {d : ℕ} (B : Crown.Base d) : Six d := ⟨B.a, B.b, B.c, B.r, B.t, B.z⟩

end
end MIPStar.Connes.Weighted
