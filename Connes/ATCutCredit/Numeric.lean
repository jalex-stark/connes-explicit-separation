module

public import Connes.BroadClip.Matrix
public import Connes.ATCutCredit.Envelope

@[expose] public section
/-!
# Scalar estimates for each of five consecutive cuts

Use two upper bounds on the input energy at every step. The first is
in units of η times the trace and decays to one such unit. The second
is an absolute fraction of the trace and controls movement, especially
when the later thresholds have less favorable rounding constants.
-/
namespace MIPStar.Connes.ATCutCredit
open BroadClip (curve)
noncomputable section

def lo (j : ℕ) : ℝ := if j = 0 then 1/2 else if j = 4 then 1/16 else 2/3
def hi (j : ℕ) : ℝ := if j = 0 then 9/16 else 15/16
def width (j : ℕ) : ℝ := curve (hi j) - curve (lo j)

def step (j : ℕ) : ℝ := if j = 0 then 55/256 else 1/256
def cap (j : ℕ) : ℝ := if j = 0 then (1/2)^27 else (1/2)^45

def rate : ℕ → ℝ
  | 0 => 2^59
  | 1 => 2^31
  | 2 => 2^16
  | 3 => 256
  | 4 => 15
  | _ => 1

def move (e t : ℝ) := 9/8*2^20*e + 2^22*t
def noise (t : ℝ) := (1/2)^18*t
def fee (e t : ℝ) := 9/2*(noise t+(5/4*move e t + 10*2^33*noise t)/2)*noise t

theorem window {j : ℕ} (hj : j < 5) :
    0 ≤ lo j ∧ hi j ≤ 1 ∧ lo j < hi j ∧ (j < 4 → (weight j)⁻¹ ≤ lo j) := by
  interval_cases j <;> norm_num [lo,hi,weight]

theorem rate_pos {j : ℕ} (hj : j ≤ 5) : 0 < rate j := by
  interval_cases j <;> norm_num [rate]

theorem cap_pos (j : ℕ) : 0 < cap j := by unfold cap; split <;> norm_num

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; split <;> norm_num

theorem pay_rate {j : ℕ} (hj : j < 5) :
    fee (rate j) 1 ≤ (16 * rate (j+1) * width j)^2 := by
  interval_cases j <;> norm_num [rate,fee,width,curve,lo,hi,noise,move]

theorem pay_cap {j : ℕ} (hj : j < 5) :
    fee (cap j) ((1/2)^70) ≤ (16 * cap (j+1) * width j)^2 := by
  interval_cases j <;> norm_num [cap,fee,width,curve,lo,hi,noise,move]

variable {e t x z v B a b w m : ℝ}

theorem pay (he : e ≤ a*m) (h : t ≤ b*m)
    (hz : 0 ≤ z) (hz' : z ≤ noise t) (hx : x ≤ move e t)
    (hv : v ≤ 5/4*x + 10*2^33*z) (h₀ : 0 ≤ v)
    (hc : fee a b ≤ (16*B*w)^2) :
    9/2*(z+v/2)*z ≤ (16*(B*m)*w)^2 := by
  have h₁ : z ≤ noise (b*m) := hz'.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have h₂ : x ≤ move (a*m) (b*m) := by
    unfold move at hx ⊢
    linarith only [hx,he,h]
  have h₃ : 9/2*(z+v/2) ≤ 9/2*(noise (b*m)+(5/4*move (a*m) (b*m) + 10*2^33*noise (b*m))/2) := by
    linarith only [hv,h₂,h₁]
  calc
    _ ≤ fee (a*m) (b*m) :=
      mul_le_mul h₃ h₁ hz ((by positivity : 0 ≤ 9/2*(z+v/2)).trans h₃)
    _ = fee a b * m^2 := by unfold fee noise move; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg m)).trans_eq (by ring)

theorem charge {j : ℕ} (hj : j < 5)
    (he : e ≤ rate j*t) (he' : e ≤ cap j*m) (h : t ≤ (1/2)^70*m)
    (hz : 0 ≤ z) (hz' : z ≤ noise t) (hx : x ≤ move e t)
    (hv : v ≤ 5/4*x + 10*2^33*z) (h₀ : 0 ≤ v) :
    9/2*(z+v/2)*z ≤ (16*min (rate (j+1)*t) (cap (j+1)*m)*width j)^2 := by
  rcases le_total (rate (j+1)*t) (cap (j+1)*m) with hlt|hlt
  · rw [min_eq_left hlt]
    exact pay he (le_of_eq (one_mul _).symm) hz hz' hx hv h₀ (pay_rate hj)
  rw [min_eq_right hlt]
  exact pay he' h hz hz' hx hv h₀ (pay_cap hj)

end
end MIPStar.Connes.ATCutCredit
