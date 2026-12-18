module

public import Connes.CrestProgram
public import Connes.Fuse.Ledger

@[expose] public section
/-! Signed cycle program.
Generated from the chosen signed cycles by emit_cert.py. -/
namespace MIPStar.Connes.Narrow

variable {G : Type} [Group G]

/-- The principal cycles followed by any diagonal equations. -/
structure Rows (R : G → G → Prop) (X : Fin 21 → G) (j : G) : Prop where
  c0 : R ((X 10)⁻¹ * (X 3) * (X 10) * (X 0)⁻¹) 1
  c1 : R ((X 10)⁻¹ * (X 4) * (X 10) * (X 3)⁻¹) 1
  c2 : R ((X 10)⁻¹ * (X 0) * (X 10) * (X 5)⁻¹) 1
  c3 : R ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R ((X 1) * (X 0) * (X 1)⁻¹ * (X 0)⁻¹) 1
  c6 : R ((X 4) * (X 5) * (X 4)⁻¹ * (X 5)⁻¹) 1
  c7 : R ((X 16) * (X 16) * (X 16) * (X 3)⁻¹) 1
  c8 : R ((X 3) * (X 3) * (X 3) * (X 17)⁻¹) 1
  c9 : R ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R ((X 1) * (X 1) * (X 1)) 1
  c11 : R ((X 3)⁻¹ * (X 5)⁻¹ * (X 3) * (X 18)⁻¹) 1
  c12 : R ((X 5)⁻¹ * (X 12) * (X 5) * (X 12)⁻¹) 1
  c13 : R ((X 5)⁻¹ * (X 12) * (X 18)⁻¹) 1
  c14 : R ((X 12) * (X 3) * (X 12)⁻¹ * (X 3)⁻¹) 1
  c15 : R ((X 9) * (X 10) * (X 9)⁻¹ * (X 10)⁻¹) 1
  c16 : R ((X 10) * (X 12) * (X 10)⁻¹ * (X 11)⁻¹) 1
  c17 : R ((X 16) * (X 2) * (X 16)⁻¹ * (X 6)⁻¹) 1
  c18 : R ((X 2) * (X 3) * (X 2)⁻¹ * (X 3)⁻¹) 1
  c19 : R ((X 1) * (X 7) * (X 1)⁻¹ * (X 8)⁻¹) 1
  c20 : R ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c21 : R ((X 8) * (X 7) * (X 8)⁻¹ * (X 19)⁻¹) 1
  c22 : R ((X 6) * (X 19)⁻¹ * (X 6)⁻¹ * (X 19)) 1
  c23 : R ((X 6) * (X 19)⁻¹ * (X 7)) 1
  c24 : R ((X 6) * (X 8) * (X 6)⁻¹ * (X 8)⁻¹) 1
  c25 : R ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c26 : R ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c27 : R ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c28 : R ((X 2) * (X 5)⁻¹ * (X 2)⁻¹ * (X 14)⁻¹) 1
  c29 : R ((X 11)⁻¹ * (X 12)⁻¹ * (X 20)⁻¹) 1
  c30 : R ((X 20) * (X 14) * (X 11) * (X 12)) 1
  c31 : R ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c32 : R ((X 13) * (X 9) * (X 13)⁻¹ * (X 15)⁻¹) 1
  c33 : R ((X 15) * (X 9) * (X 15)⁻¹ * (X 9)⁻¹) j

/-- Substitution in the exact direction. -/
def compact (X : Fin 24 → G) : Fin 21 → G
  | 0 => (X 0)
  | 1 => (X 1)
  | 2 => (X 2)
  | 3 => (X 4)
  | 4 => (X 5)
  | 5 => (X 6)
  | 6 => (X 7)
  | 7 => (X 8)
  | 8 => (X 9)
  | 9 => (X 10)
  | 10 => (X 3) * (X 1)⁻¹
  | 11 => (X 12)
  | 12 => (X 13)
  | 13 => (X 2)⁻¹ * (X 6) * (X 2)
  | 14 => (X 2) * (X 6)⁻¹ * (X 2)⁻¹
  | 15 => (X 2)⁻¹ * (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2)
  | 16 => (X 1) * (X 4)⁻¹ * (X 4)⁻¹ * (X 4)⁻¹ * (X 4)⁻¹ * (X 4)⁻¹ * (X 4)⁻¹
  | 17 => (X 4) * (X 4) * (X 4)
  | 18 => (X 4)⁻¹ * (X 6)⁻¹ * (X 4)
  | 19 => (X 21)
  | _ => (X 12)⁻¹ * (X 13)⁻¹

/-- Substitution at the common vector before the finite cut. -/
def restore (X : Fin 21 → G) : Fin 24 → G
  | 0 => (X 0)
  | 1 => (X 1)
  | 2 => (X 2)
  | 3 => (X 10) * (X 1)
  | 4 => (X 3)
  | 5 => (X 4)
  | 6 => (X 5)
  | 7 => (X 6)
  | 8 => (X 7)
  | 9 => (X 8)
  | 10 => (X 9)
  | 11 => (X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹
  | 12 => (X 11)
  | 13 => (X 12)
  | 14 => (X 2) * (X 9) * (X 2)⁻¹
  | 15 => (X 2) * (X 5) * (X 2)⁻¹
  | 16 => (X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹
  | 17 => (X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹
  | 18 => (X 0) * (X 0) * (X 0)
  | 19 => (X 3) * (X 0) * (X 3)⁻¹
  | 20 => (X 6) * (X 2) * (X 6)⁻¹
  | 21 => (X 19)
  | 22 => (X 12) * (X 11)
  | _ => (X 5) * (X 3)

/-- A signed solution in the same group as the original model. -/
structure Solution (G : Type) [Group G] where
  base : Crown.Solution G
  X : Fin 21 → G
  walks : Rows Eq X base.j

/-- The lift data for the 24-letter scheme. -/
structure Seed (R : G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R ((X 3) * (X 10) * (X 3)⁻¹ * (X 10)⁻¹) 1
  c3 : R ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R ((X 1) * (X 1) * (X 1)) 1
  c10 : R ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R ((X 7) * (X 8) * (X 21)⁻¹) 1
  c36 : R ((X 3) * (X 3) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 10)⁻¹) 1
  c37 : R ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c38 : R ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c39 : R ((X 3) * (X 3) * (X 10)⁻¹ * (X 11) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1

end MIPStar.Connes.Narrow
