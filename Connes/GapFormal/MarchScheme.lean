import Connes.GapFormal.MarchNorm

/-! costshift.tex, eq:jointloss. Interface for the three seed blocks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)

/-- The three restricted readouts determine the phase, and the full block determines the
reference restriction given the reported prefix. All labels can use padding (eq:jointloss). -/
structure Scheme (Q V : Type) [AddCommGroup V] where
  mark : Q → V → V → Bool
  linear : ∀ q u, Parity (mark q u)
  test : Fin 3 → Q × V → Q × V
  ref : Fin 3 → Q × V → Q × V
  block : Fin 3 → V → V
  bad : Fin 3 → V → Q × V → Bool
  combine : ∀ z u, (∀ i, bad i u (test i z) = false) → mark z.1 u = mark z.1 z.2
  agree : ∀ i z u, block i u = block i z.2 → bad i u (ref i z) = false

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V

/-- Sign determined by the scheme's parity (eq:jointloss). -/
def sign (q : Q) (u k : V) := sgn (K.mark q u k)

omit [Fintype V] in
/-- Every sign has square one (eq:jointloss). -/
lemma sign_sq (q : Q) (u k : V) : (sign K q u k)^2 = 1 := by
  unfold sign sgn
  split <;> norm_num

/-- Two parity signs have nonnegative mean product (eq:jointloss). -/
lemma cross (q : Q) (u w : V) :
    0 ≤ (U V).E (fun k => sign K q u k * sign K q w k) := by
  simp only [sign,← sgn_xor,Incidence.frequency_mean]
  have h : freq (U V).w (fun k => K.mark q u k ^^ K.mark q w k) ≤ 1/2 :=
    parity_le_half ((K.linear q u).xor (K.linear q w))
  linarith only [h]

/-- The mean squared sign difference is at most two (eq:jointloss). -/
lemma sign_diff (q : Q) (u w : V) :
    (U V).E (fun k => (sign K q u k - sign K q w k)^2) ≤ 2 := by
  simp only [sub_sq,sign_sq,mul_assoc,Draw.add,Draw.sub,Draw.const,Draw.scale]
  linarith only [cross K q u w]

/-- Price the signed midpoint discrepancy by five fourths (eq:jointloss). -/
lemma sign_mid (q : Q) (u w : V) :
    (U V).E (fun k => (sign K q u k - sign K q w k * (1/2))^2) ≤ 5/4 := by
  have e : ∀ x y : ℝ, (x-y*(1/2))^2 = x^2-x*y+y^2/4 := by intros; ring
  simp only [e,sign_sq,Draw.add,Draw.sub,Draw.const]
  linarith only [cross K q u w]

/-- Select a disagreeing test block when one exists (eq:jointloss). -/
def pick (z : Z) (u : V) : Fin 3 :=
  if h : ∃ i, K.bad i u (K.test i z) then h.choose else 0

omit [Fintype V] in
/-- When the selected block passes the two parity functions agree (eq:jointloss). -/
lemma picked (z : Z) (u : V) (h : K.bad (pick K z u) u (K.test (pick K z u) z) ≠ true) :
    sign K z.1 u = sign K z.1 z.2 := by
  suffices hh : ∀ i, K.bad i u (K.test i z) = false from by
    funext k
    simp only [sign,K.combine z u hh]
  intro i
  by_contra! he
  have hx : ∃ i, K.bad i u (K.test i z) := ⟨i,by simpa using he⟩
  rw [pick,dif_pos hx] at h
  exact h hx.choose_spec

#print axioms sign_diff
#print axioms sign_mid
#print axioms picked
end MIPStar.GapFormal.ScalePrice.Travel
