import Connes.GapFormal.FolioBand

/-! costfree.tex. Controlled translation characters of a stable fiber. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (f : V → Q) (L : Q → V →ₗ[F] V)

/-- Require translations selected by a reported value to preserve that value (sec:freegame). -/
def Stable := ∀ s k, f (s + L (f s) k) = f s
/-- First-register translation by a specified vector (sec:freegame). -/
def x (t : V) := weyl p 0 (t,0)
/-- First-register phase observable at a specified frequency (sec:freegame). -/
def z (t : V) := weyl p (t,0) 0

/-- Additive family of translations along a linear map (sec:freegame). -/
def groupX (t : V →ₗ[F] V) : Action V (V × V) :=
  translations p 0 (oneReg.comp t.toAddMonoidHom) (fun _ _ => (pairing p).zero_left _)

/-- Spectral measurement of the translations at the selected value (sec:freegame). -/
def spectrum (q : Q) := (groupX p (L q)).measure p.twist p.injective

include p in
omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- A stable translation preserves membership in the entire fiber (sec:freegame). -/
lemma invariant (h : Stable f L) (q : Q) (k s : V) :
    f (s + L q k) = q ↔ f s = q := by
  constructor
  · intro a
    have w := h (s+L q k) k
    rw [a,add_assoc,p.twist.two p.injective,add_zero] at w
    exact w
  intro a
  exact (congrArg (fun o => f (s + L o k)) a.symm).trans ((h s k).trans a)

omit [Fintype Q] in
/-- The selected readout commutes with translations along its fiber (sec:freegame). -/
lemma preserve (h : Stable f L) (q : Q) (k : V) :
    Commute (band f q) (x p (L q k)) := by
  show band f q * x p (L q k) = x p (L q k) * band f q
  ext i j
  rw [band,diagonal_mul,mul_diagonal,x,weyl,of_apply]
  by_cases a : i + (L q k,0) = j
  · subst j
    simp only [Prod.fst_add,invariant p f L h,ite_mul,zero_mul,mul_ite,mul_zero,
      mul_one,one_mul,if_true]
  simp [a]

omit [Fintype Q] in
/-- The readout commutes with all corresponding spectral projections (sec:freegame). -/
lemma preserve_e (h : Stable f L) (q : Q) (u : V) :
    Commute (band f q) ((spectrum p L q).E u) := by
  change band f q * (groupX p (L q)).E p.twist u = (groupX p (L q)).E p.twist u * band f q
  rw [Action.E,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (_ • ·) (preserve p f L h q k).eq

#print axioms preserve
#print axioms preserve_e
end MIPStar.GapFormal.ScalePrice.Bell
