import Connes.GapFormal.WideFail

/-! costrank.tex. Point and line failures give a density score for the low tariff branch. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Effective separation after raw collision and incidence losses (sec:directions). -/
def edge := 1-Grove.Raw.err-W.s₀
variable (ρ : Reports F) (g : Label F)

/-- Bound point collision mass using proximity to the modes (sec:directions). -/
lemma compared (q : Fintype.card F = 2^18) :
    1-loss ρ ≤ 1-tau ρ g + (2*tau ρ g-1)*apart (Pts) (mode ρ) g.val +
      radius + Grove.Raw.err := by
  have k := (Pts).mono fun x => compare_symbol (pointLaw ρ x) (g.val x)
    (tau ρ g) _ (zeta_le ρ g x)
  change (Pts).E (fun x => mass (pointLaw ρ x).w) ≤
    (Pts).E (fun x => 1-tau ρ g + (2*tau ρ g-1)*δ₀ (mode ρ x) (g.val x) +
      |across (failure ρ g) x-tau ρ g|+(across (failure ρ g) x-zeta ρ g x)) at k
  rw [Draw.add,Draw.add,Draw.add,Draw.const,Draw.scale,Draw.sub,across_mean] at k
  have i : (Lns).E (failure ρ g) = tau ρ g := rfl
  rw [i] at k
  unfold loss apart
  linarith only [k,fail_deviation ρ g q,zeta_lower ρ g q,
    mul_le_of_le_one_right (by norm_num [Grove.Raw.err] : 0 ≤ Grove.Raw.err) (tau_cap ρ g)]

variable (q : Fintype.card F = 2^18)
include q

/-- The nearby raw label has mean line failure below one half (sec:directions). -/
lemma tau_lt (h : tariff ρ ≤ fee) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold fee θ at j
  unfold radius Grove.Raw.err at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]

/-- Bound the second point failure moment using conditional line failure (sec:directions). -/
lemma zeta_square : (Pts).E (fun x => (zeta ρ g x)^2) ≤ (tau ρ g)^2 + W.s₀*tau ρ g := by
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  have k := (Pts).mono fun x => pow_le_pow_left₀ (zeta_nn ρ g x) (zeta_le ρ g x) 2
  exact k.trans (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

/-- Obtain the raw quadratic lower bound on point loss (sec:directions). -/
lemma quadratic : 2*tau ρ g*(edge-tau ρ g) ≤ loss ρ := by
  have i (x : V F) : 2*zeta ρ g x - 2*(zeta ρ g x)^2 ≤
      1-mass (pointLaw ρ x).w := by
    unfold zeta
    linarith only [two_classes (pointLaw ρ x) (g.val x)]
  have k := (Pts).mono i
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.sub,Draw.const] at k
  unfold edge loss
  linarith only [zeta_lower ρ g q,zeta_square ρ g q,k]


#print axioms tau_lt
#print axioms quadratic
end MIPStar.GapFormal.ScalePrice.Wide
