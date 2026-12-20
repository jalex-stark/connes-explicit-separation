import Connes.Dinur.BridgePath.Walk

/-! An actual character-square path for one fixed pair of masks. A mask
specifies Boolean parities on the full local answers, including refinements.
The derived entries are products in a single prompt, not new measurements. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder

structure Mask (A B : Type) where
  a : A → Bool
  b : A → Bool
  c : A → Bool
  d : A → Bool
  g : A → Bool
  h : A → Bool
  a' : B → Bool
  b' : B → Bool
  c' : B → Bool
  d' : B → Bool
  e' : B → Bool
  f' : B → Bool
  twist : Bool

variable {A B L ι κ : Type}

namespace Mask
variable (m : Mask A B)

def e (a : A) := m.a a ^^ m.b a
def f (a : A) := m.c a ^^ m.d a
def i (a : A) := m.g a ^^ m.h a
def g' (b : B) := m.a' b ^^ m.c' b
def h' (b : B) := m.b' b ^^ m.d' b
def i' (b : B) := m.twist ^^ (m.e' b ^^ m.f' b)

/-- The second path is the first with the first two columns exchanged. -/
def swap : Mask A B :=
  ⟨m.b, m.a, m.d, m.c, m.h, m.g, m.b', m.a', m.d', m.c', m.e', m.f', m.twist⟩

theorem swap_e : m.swap.e = m.e := funext fun _ => Bool.xor_comm _ _
theorem swap_f : m.swap.f = m.f := funext fun _ => Bool.xor_comm _ _
theorem swap_i : m.swap.i = m.i := funext fun _ => Bool.xor_comm _ _

end Mask

structure Board (L A B ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype A] [Fintype B] where
  row1 : Projectors A ι
  row2 : Projectors A ι
  row3 : L → Projectors A ι
  col1 : Projectors B κ
  col2 : Projectors B κ
  col3 : Projectors B κ

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

def joint (P : Projectors A ι) (Q : Projectors B κ) (f : A → Bool) (g : B → Bool) :
    Op (ι × κ) := obs P f ⊗ₖ obs Q g

theorem joint_unit (P : Projectors A ι) (Q : Projectors B κ) (f : A → Bool) (g : B → Bool) :
    (joint P Q f g)ᴴ * joint P Q f g = 1 := kron_unit (obs_unit P f) (obs_unit Q g)

private theorem left_reduce (a b c d e f g h i : Op ι)
    (hgi : h * g * i = 1) (abe : a * b * e = 1) (fc : f * c = d) :
    a * b * h * g * i * e * f * c = d := by
  rw [Matrix.mul_assoc (a*b) h g, Matrix.mul_assoc (a*b) (h*g) i,
    hgi, Matrix.mul_one, abe, Matrix.one_mul, fc]

private theorem right_reduce (a b c d e f g h i : Op κ) (s : ℝ)
    (dbh : d * b * h = 1) (ief : i * e * f = s • (1 : Op κ)) (gc : g * c = a) :
    d * b * h * g * i * e * f * c = s • a := by
  rw [dbh, Matrix.one_mul, Matrix.mul_assoc g i e, Matrix.mul_assoc g (i*e) f,
    ief, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gc]

private theorem triple_rev (P : Projectors A ι) (f g : A → Bool) :
    obs P g * obs P f * obs P (fun a => f a ^^ g a) = 1 := by
  rw [obs_comm P g f, obs_mul, obs_square]

namespace Board

variable (S : Board L A B ι κ)

def swap : Board L A B ι κ := ⟨S.row1, S.row2, S.row3, S.col2, S.col1, S.col3⟩

def start (m : Mask A B) := joint S.row1 S.col2 m.a m.d'
def finish (m : Mask A B) := obs S.row2 m.d ⊗ₖ (sgn m.twist • obs S.col1 m.a')

def op12 (m : Mask A B) := joint S.row1 S.col2 m.b m.b'
def op32 (l : L) (m : Mask A B) := joint (S.row3 l) S.col2 m.h m.h'
def op31 (l : L) (m : Mask A B) := joint (S.row3 l) S.col1 m.g m.g'
def op33 (l : L) (m : Mask A B) := joint (S.row3 l) S.col3 m.i m.i'
def op13 (m : Mask A B) := joint S.row1 S.col3 m.e m.e'
def op23 (m : Mask A B) := joint S.row2 S.col3 m.f m.f'
def op21 (m : Mask A B) := joint S.row2 S.col1 m.c m.c'

/-- Exact endpoint reduction. Tensor multiplication separates the players.
Each cancellation takes place entirely within one row or one column. -/
theorem endpoints (l : L) (m : Mask A B) :
    S.start m * S.op12 m * S.op32 l m * S.op31 l m * S.op33 l m * S.op13 m *
      S.op23 m * S.op21 m = S.finish m := by
  simp only [start, finish, op12, op32, op31, op33, op13, op23, op21, joint,
    ← mul_kronecker_mul]
  congr 1
  · apply left_reduce
    · exact triple_rev (S.row3 l) m.g m.h
    · rw [obs_mul]
      exact obs_square S.row1 m.e
    · unfold Mask.f
      rw [← obs_mul, obs_comm S.row2 m.c m.d, Matrix.mul_assoc, obs_square, Matrix.mul_one]
  · apply right_reduce
    · exact triple_rev S.col2 m.b' m.d'
    · unfold Mask.i'
      rw [obs_twist, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, obs_mul, obs_square]
    · unfold Mask.g'
      rw [← obs_mul, Matrix.mul_assoc, obs_square, Matrix.mul_one]

def term (v : ι × κ → ℂ) (D : Op (ι × κ)) := chord v (D *ᵥ v)

def endpoint (x : ι × κ → ℂ) (m : Mask A B) := chord (S.start m *ᵥ x) (S.finish m *ᵥ x)

/-- The unnormalised seven-step estimate at a fixed mask. -/
theorem path (l : L) (m : Mask A B) (x y : ι × κ → ℂ) :
    S.endpoint x m ≤ bill (chord x y)
      (term x (S.op12 m)) (term y (S.op32 l m)) (term y (S.op31 l m))
      (term y (S.op33 l m)) (term x (S.op13 m)) (term x (S.op23 m)) (term x (S.op21 m)) := by
  unfold endpoint
  rw [← S.endpoints l m]
  apply walk
  all_goals apply joint_unit

end Board

#print axioms Board.endpoints
#print axioms Board.path
end MIPStar.Connes.Dinur.BridgePath
