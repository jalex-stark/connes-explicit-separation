import Connes.GapFormal.RimPair

/-! costpacked.tex. Field-linear restriction and the fixed twist character. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

variable (P : Pairing F V)

/-- Pull back a full field character to the parameter space (sec:packed). -/
def Pairing.pull (L : V →ₗ[F] V) : V →ₗ[F] V :=
  P.form.symm.toLinearMap.comp (L.dualMap.comp P.form.toLinearMap)

omit [Fintype V] [Fintype F] in
/-- Move a linear map through the binary pairing by its dual map (sec:packed). -/
lemma Pairing.pulled (L : V →ₗ[F] V) (a b : V) :
    P.twist.bit (P.pull L a) b = P.twist.bit a (L b) := by
  simp only [twist,pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply]

omit [Fintype F] [Fintype V] in
/-- The binary pairing is additive in its first argument (sec:packed). -/
lemma Pairing.addL (a b c : V) : P.twist.bit (a+b) c =
    (P.twist.bit a c ^^ P.twist.bit b c) := P.twist.left c a b

/-- A parametrized subspace for a row-three prompt (sec:packed). -/
structure Plane where
  u : V →ₗ[F] V
  w : V →ₗ[F] V
  symmetry : ∀ x y, P.form (u x) (w y) = P.form (u y) (w x)

namespace Plane
variable {P} (S : Plane P)

/-- Combine the two pulled-back linear maps of a plane (sec:packed). -/
def joint : V × V →ₗ[F] V :=
  (P.pull S.u).coprod (P.pull S.w)

omit [Fintype F] [Fintype V] in
/-- Evaluate the combined pullback against a sampled argument (sec:packed). -/
lemma combined (x y s : V) : P.twist.bit (S.joint (x,y)) s =
    (P.twist.bit x (S.u s) ^^ P.twist.bit y (S.w s)) := by
  rw [joint,LinearMap.coprod_apply,P.addL,P.pulled,P.pulled]

/-- Binary pairing of the two coordinates of a plane point (sec:packed). -/
def diagonal (x : V) := P.twist.bit (S.u x) (S.w x)

omit [Fintype F] [Fintype V] in
/-- The cross terms in the diagonal expression match by plane symmetry (sec:packed). -/
lemma compatible (x y : V) : P.twist.bit (S.u x) (S.w y) =
    P.twist.bit (S.u y) (S.w x) := by
  simp only [Pairing.twist,S.symmetry x y]

omit [Fintype F] [Fintype V] in
/-- The diagonal pairing is an additive parity (sec:packed). -/
lemma character : Parity S.diagonal := by
  intro x y
  rw [diagonal,diagonal,diagonal,map_add,map_add,P.addL,
    P.twist.right,P.twist.right,S.compatible x y]
  exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c)) _ _ _

/-- The column-three constant. Its coordinates need no circuit cells (sec:packed). -/
def offset := (P.twist.complete P.symmetric P.injective S.character).choose

omit [Fintype F] in
/-- Evaluate the parity represented by the chosen offset (sec:packed). -/
lemma offset_bit (s : V) :
    P.twist.bit S.offset s = P.twist.bit (S.u s) (S.w s) :=
  congrFun (P.twist.complete P.symmetric P.injective S.character).choose_spec s

end Plane
#print axioms Pairing.pulled
#print axioms Plane.combined
#print axioms Plane.offset_bit
end MIPStar.GapFormal.ScalePrice.Incidence
