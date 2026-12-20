import Connes.GapFormal.QuadScreen

/-! costpower.tex eq:quadratic. Expectations over the original full play. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : Game X Y A B} {x : I → D → X} {y : J → D → Y}
  (S : QStrategy I J (D → A) (D → B) ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J


/-- Full question and answer expectation (eq:quadratic). -/
def weigh (f : I → J → (D → A) → (D → B) → ℝ) :=
  (UI).E fun i => (UJ).E fun j => ∑ a, ∑ b, f i j a b * S.corr i j a b

/-- Test any statistic of the Boolean profile (eq:quadratic). -/
def sample (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) (f : (D → Bool) → ℝ) :=
  weigh S fun i j a b => f (profile G x y i j a b)

/-- The sampled score is monotone in the payoff on win patterns (eq:quadratic). -/
lemma mono {f g : (D → Bool) → ℝ} (h : ∀ b, f b ≤ g b) :
    sample S G x y f ≤ sample S G x y g :=
  (UI).mono fun i => (UJ).mono fun j => sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (h _) (S.corr_isProb.nonneg i j a b)

/-- Exchange a finite expectation with the sampled play (eq:quadratic). -/
lemma avg_sample [Fintype H] (p : Draw H) (f : H → (D → Bool) → ℝ) :
    p.E (fun h => sample S G x y (f h)) = sample S G x y (fun b => p.E fun h => f h b) := by
  unfold sample weigh
  rw [p.flip]
  refine (UI).cong fun i => ?_
  rw [p.flip]
  simp only [Draw.sum,Draw.scale']

/-- Compute the sample of a scaled complement (eq:quadratic). -/
lemma charge (c : ℝ) (f : (D → Bool) → ℝ) :
    sample S G x y (fun b => c*(1-f b)) = c*(1-sample S G x y f) := by
  simp only [sample,weigh,mul_assoc,sub_mul,one_mul,← Finset.mul_sum,sum_sub_distrib,
    S.corr_isProb.sum_eq_one,Draw.scale,Draw.sub,Draw.const]

/-- All-site success implies success on the inspected positions (eq:quadratic). -/
theorem pass_le (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) (s : T → D) :
    (game G x y).winProb S.corr ≤ sample S G x y (hit s) := by
  have e : (game G x y).winProb S.corr =
      sample S G x y (hit (id : D → D)) := by
    change avg (game G x y) (fun i j => ∑ a, ∑ b, if (game G x y).V i j a b then
      S.corr i j a b else 0) = _
    have g : Free (game G x y) := uniform _
    rw [g.avg]
    simp only [game,freeGame,sample,weigh,hit,id_eq,decide_eq_true_eq,ite_mul,one_mul,zero_mul]
  rw [e]
  apply mono
  intro b
  unfold hit
  split
  · rename_i h
    simp only [id_eq] at h
    rw [if_pos (fun t => h (s t))]
  · split <;> norm_num

#print axioms avg_sample
#print axioms charge
#print axioms pass_le
end MIPStar.GapFormal.Power
