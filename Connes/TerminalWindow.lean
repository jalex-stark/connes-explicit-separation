module

public import Connes.Refine.Recover
public import Connes.GyzInterface
public import Connes.TerminalProfile

@[expose] public section
/-! TERMINAL §6. Scalar hypotheses for the two channel powers.
The budget for the tests is independent of the number of summands. -/
namespace MIPStar.Connes.Terminal

open ThomGame.Analysis Crown
noncomputable section

structure Window where
  gapBits : ℕ
  rhoBits : ℕ
  buffer : ℝ
  root : ℝ
  mass : ℝ
  radius : ℝ
  axis : ℝ
  mixed : ℝ

namespace Window
variable (w : Window)

def gap := tiny w.gapBits
def rho := tiny w.rhoBits
def delta := w.rho / 128
def steps := 2^(w.gapBits+9)
def total := w.steps * 2^7

theorem steps_cast : (w.steps : ℝ) = 2^(w.gapBits+9) := by
  simp only [steps,Nat.cast_pow,Nat.cast_ofNat]

theorem total_cast : (w.total : ℝ) = 2^(w.gapBits+16) := by
  rw [total,Nat.cast_mul,steps_cast,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

theorem steps_even : Even w.steps := by
  refine ⟨2^(w.gapBits+8),?_⟩
  rw [steps,show w.gapBits+9 = w.gapBits+8+1 by omega,pow_succ,mul_two]

theorem gap_pos : 0 < w.gap := tiny_pos _
theorem gap_le : w.gap ≤ 1 := (tiny_anti (Nat.zero_le _)).trans_eq (by norm_num [tiny])
theorem rho_pos : 0 < w.rho := tiny_pos _
theorem delta_pos : 0 < w.delta := div_pos w.rho_pos (by norm_num)

structure Valid : Prop where
  long : 29 ≤ w.gapBits
  narrow : 10 ≤ w.rhoBits
  wide : w.rhoBits ≤ 128
  root : 0 ≤ w.root
  mass : 2*(4096*w.buffer^2 + 2048*w.steps*w.root^2/w.delta) ≤ w.mass
  radius : 0 ≤ w.radius
  radius_sq : w.rho ≤ w.radius^2
  axis : 0 ≤ w.axis
  axis_sq : 2*w.mass ≤ w.axis^2
  axis_more : w.mass + 2*w.rho ≤ w.axis^2
  mixed : 113*w.radius + 2*w.axis ≤ w.mixed

theorem half : (1-w.gap)^(2^w.gapBits : ℕ) ≤ 1/2 := by
  have h := w.gap_pos
  have h₁ : 2 ≤ (1+w.gap)^(2^w.gapBits : ℕ) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ w.gap) (2^w.gapBits))
    have t : (2:ℝ)^w.gapBits * w.gap = 1 := by
      rw [gap,tiny,← mul_pow]
      norm_num
    rw [Nat.cast_pow,Nat.cast_ofNat,t]
    norm_num
  have h₂ : 0 ≤ (1-w.gap) := sub_nonneg.mpr w.gap_le
  have h₃ : (1+w.gap)*(1-w.gap) ≤ 1 := by linarith only [sq_nonneg w.gap]
  have h₄ := pow_le_one₀ (mul_nonneg (by linarith : 0 ≤ 1+w.gap) h₂) h₃ (n := 2^w.gapBits)
  rw [mul_pow] at h₄
  have h₅ := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₂ (2^w.gapBits))).trans h₄
  linarith only [h₅]

variable {w} (hw : w.Valid)
include hw

theorem Valid.rho_small : w.rho ≤ 1/1024 :=
  (tiny_anti hw.narrow).trans_eq (by norm_num [tiny])

theorem Valid.decay (n : ℕ) (hn : w.steps ≤ n) : (1-w.gap)^n ≤ w.rho^4 := by
  have hbase := sub_nonneg.mpr w.gap_le
  have hle : 1 - w.gap ≤ 1 := sub_le_self _ w.gap_pos.le
  have hk : 2^w.gapBits * (w.rhoBits*4) ≤ n := by
    rw [steps,pow_add] at hn
    exact le_trans (Nat.mul_le_mul_left _ (by have := hw.wide; norm_num; omega)) hn
  apply (pow_le_pow_of_le_one hbase hle hk).trans
  rw [pow_mul,rho,tiny,← pow_mul (1/2:ℝ)]
  exact pow_le_pow_left₀ (pow_nonneg hbase _) w.half _

theorem Valid.loss_bound {b a : ℝ} (hb : b ≤ w.mass) (ha : a ≤ b+2*w.rho) :
    113*Real.sqrt w.rho + Real.sqrt (2*b) + Real.sqrt a ≤ w.mixed := by
  have hu := Real.sqrt_le_iff.mpr ⟨hw.radius,hw.radius_sq⟩
  have hv : Real.sqrt (2*b) ≤ w.axis := Real.sqrt_le_iff.mpr
    ⟨hw.axis,by linarith only [hb,hw.axis_sq]⟩
  have ht : Real.sqrt a ≤ w.axis := Real.sqrt_le_iff.mpr
    ⟨hw.axis,by linarith only [ha,hb,hw.axis_more]⟩
  linarith only [hu,hv,ht,hw.mixed]

end Window

def basicWindow : Window :=
  ⟨50,86,tiny 110,tiny 120,tiny 75,tiny 43,tiny 37,tiny 35⟩

theorem basic_valid : basicWindow.Valid := by
  constructor <;> norm_num [Window.steps_cast,basicWindow,Window.delta,Window.rho,tiny]

#print axioms basic_valid
#print axioms Window.Valid.decay
end
end MIPStar.Connes.Terminal
