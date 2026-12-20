import Connes.GapFormal.Leakage

/-! Dinur/paper/costmoving.tex, eq:moving. Control the interior cross
term at the displaced center, including the change of the two means. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- Young's inequality for the real inner product of complex vectors (eq:moving). -/
lemma ip_young (a b : ι → ℂ) (s : ℝ) :
    2*s*ip a b ≤ N₂ a+s^2*N₂ b := by
  have h := sq_nonnegative (a-s • b)
  rw [sq_sub,sq_scale,ip_smul_r] at h
  linarith only [h]

/-- Bound the error in the cross term after shifting both vectors (eq:moving). -/
private lemma shifted_cross {a b r w : ι → ℂ} {V : ℝ} (hs : 0 < s)
    (he : N₂ a+N₂ b ≤ V) (hd : N₂ r+N₂ w ≤ s^2*V) :
    2*ip a b ≤ 2*ip (a-r) (b-w)+(2+s)*s*V := by
  have h := sq_nonnegative (r+w)
  rw [sq_plus] at h
  have k := ip_young w a s
  rw [ip_sym w a] at k
  rw [ip_sub_l,ip_sub_r,ip_sub_r]
  apply le_of_mul_le_mul_left _ hs
  linarith only [k,ip_young r b s,mul_nonneg hs.le h,hd,
    mul_le_mul_of_nonneg_left hd hs.le,mul_le_mul_of_nonneg_left he (sq_nonneg s)]

/-- Bound the correlated pairing above by the independent pairing plus variance costs
(eq:moving). -/
lemma Coupled.ip_upper (h : Coupled p q μ s) (f : X → ι → ℂ) (g : Y → ι → ℂ) :
    2*μ.E (fun z => ip (f z.1) (g z.2)) ≤
      2*ip (p.mean f) (q.mean g) + s*(var p f + var q g) := by
  have he := h.corr f g zero_lt_one
  rw [inv_one,one_mul,one_mul] at he
  linarith only [he,le_abs_self (μ.E (fun z => ip (f z.1) (g z.2))-ip (p.mean f) (q.mean g))]

/-- Bound the independent pairing above by the correlated pairing plus variance costs
(eq:moving). -/
lemma Coupled.ip_lower (h : Coupled p q μ s) (f : X → ι → ℂ) (g : Y → ι → ℂ) :
    2*ip (p.mean f) (q.mean g) ≤
      2*μ.E (fun z => ip (f z.1) (g z.2)) + s*(var p f + var q g) := by
  have he := h.corr f g zero_lt_one
  rw [inv_one,one_mul,one_mul] at he
  linarith only [he,neg_le_abs (μ.E (fun z => ip (f z.1) (g z.2))-ip (p.mean f) (q.mean g))]

variable [DecidableEq ι] (L : Family p ι) (R : Family q ι)

omit [DecidableEq ι] in
/-- Control the squared norm of the mean residual by the full spread (eq:moving). -/
lemma Family.mean_bound (C : ι → ℂ) :
    N₂ (p.mean L.U-L.M *ᵥ C) ≤ p.spread L.U C := by
  simpa only [L.mean_residual] using (p.jensen (L.residual C)).trans (L.residual_le C)

/-- The contribution of the two shifted projections and the correlation, with the precise (3+s)s
multiplier (eq:moving). -/
theorem Coupled.cross_error (h : Coupled p q μ s) (hs : 0 < s) (C : ι → ℂ) :
    2*μ.E (fun z => ip (L.residual C z.1) (R.residual C z.2)) ≤
    2*ip (p.mean L.U-smooth s L.M *ᵥ C) (q.mean R.U-smooth s R.M *ᵥ C) +
      (3+s)*s*(p.spread L.U C + q.spread R.U C) := by
  have h₁ := h.ip_upper (L.residual C) (R.residual C)
  rw [L.mean_residual,R.mean_residual] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    ((var_le p _).trans (L.residual_le C)) ((var_le q _).trans (R.residual_le C))) hs.le
  have h₃ := add_le_add (L.movement hs.le C) (R.movement hs.le C)
  rw [← mul_add] at h₃
  have h₄ := shifted_cross hs (add_le_add (L.mean_bound C) (R.mean_bound C)) h₃
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₄
  linarith only [h₁,h₂,h₄]

#print axioms Coupled.ip_upper
#print axioms Coupled.cross_error
end MIPStar.GapFormal.Moving
