import Connes.GapFormal.Exterior

/-! Dinur/paper/costprices.tex, eq:0628. Joint charge for the distance
between question-dependent vectors, including the checked logarithmic price. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset Real
set_option maxHeartbeats 1100000

variable {J : Type} {price : J → Penalty} {d i D : ℝ}

/-- The price of one unit each of full and projected displacement (eq:0628). -/
def separationPrice := Penalty.joint (1256/1000) (by norm_num)

/-- The integrated fee for separation is at most one (eq:0628). -/
lemma separation_fee : separationPrice.fee ≤ 1 := by
  rw [separationPrice,Penalty.joint_fee]
  have h := sum_le_exp_of_nonneg (x := 250/157) (by norm_num) 11
  norm_num [sum_range_succ,Nat.factorial] at h
  have u : log (1256/1000 / (1256/1000 - 1)) ≤ 250/157 := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith only [h]
  linarith only [u]

/-- The separation price bounds full plus projected cost by 1.256 times the charge (eq:0628). -/
lemma Cost.separation (h : Cost price d i D) (hc : separationPrice ∈ Set.range price) :
    d+i ≤ 1256/1000*D := by
  obtain ⟨k,hk⟩ := hc
  have t := h.joint k 1 zero_le_one
  rw [hk,mul_one] at t
  simpa only [separationPrice,Penalty.joint,one_mul] using t separation_fee

/-- The individual image price bounds the projected cost by half the charge (eq:0628). -/
lemma Cost.half (h : Cost price d i D) (hc : Penalty.projected ∈ Set.range price) :
    i ≤ D/2 := by
  obtain ⟨k,hk⟩ := hc
  have t := h.joint k 2 (by norm_num)
  rw [hk,Penalty.half] at t
  norm_num [Penalty.projected] at t
  linarith only [t]

/-- Real inner products distribute over addition on the right (eq:0628). -/
lemma ip_add_r {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip x (y+z) = ip x y + ip x z := by simp only [ip,dotProduct_add,Complex.add_re]

/-- Real inner products distribute over addition on the left (eq:0628). -/
lemma ip_add_l {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip (x+y) z = ip x z + ip y z := by rw [ip_sym,ip_add_r,ip_sym z x,ip_sym z y]

/-- Expand the squared norm of the sum with its real cross term (eq:0628). -/
lemma sq_plus {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    BridgeJoin.sq (x+y) = BridgeJoin.sq x + BridgeJoin.sq y + 2*ip x y := by
  rw [← ip_self,ip_add_l,ip_add_r,ip_add_r,ip_sym y x,ip_self,ip_self]
  ring

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)

/-- The exterior contributes its norm only once (eq:0628). -/
theorem Exposure.separation (hc : separationPrice ∈ Set.range price) (x : X) (y : Y) :
    BridgeJoin.sq (S.u x - S.v y) ≤ 1256/1000*S.D x y := by
  let R := S.both x y
  let a := S.z x y - S.u x
  let b := S.z x y - S.v y
  have h : 0 ≤ BridgeJoin.sq (R *ᵥ a + R *ᵥ b) := sq_nonnegative _
  have hp : ip (R *ᵥ a) (R *ᵥ b) = ip a b := S.exterior x y
  have e : S.u x - S.v y = b-a := by unfold a b; abel
  rw [sq_plus,hp] at h
  rw [e,sq_sub,ip_sym b a]
  refine le_trans ?_ ((S.cost x y).separation hc)
  change _ ≤ BridgeJoin.sq a + BridgeJoin.sq b +
    (BridgeJoin.sq (R *ᵥ a) + BridgeJoin.sq (R *ᵥ b))
  linarith only [h]

#print axioms separation_fee
#print axioms Cost.half
#print axioms Exposure.separation
end MIPStar.GapFormal.Image
