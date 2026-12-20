import Connes.GapFormal.RawFunding
import Connes.GapFormal.HarmonicPrice

/-! costblock.tex eq:blockprice at the raw line collision and incidence rates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Harmonic Block Real BridgeLift
/-- Upper bound on collision of distinct raw line reports (eq:blockprice). -/
def err : ℝ := 18/10000
/-- Upper bound on the reciprocal field size in the sampling estimate (eq:blockprice). -/
def rep : ℝ := 4/1000000

variable {I J K Z E M V C T Z₀ B : ℝ}

/-- Absorb the between-point variation into energy and variance (eq:blockprice). -/
lemma move_bound (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (e : 0 ≤ E) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(err*E)) + √(rep*(V+I))) :
    V ≤ 4/1000*E + 2/10000*M := by
  have a := (sqrt_le_iff.mp l).2
  have s := sq_nonneg (√(2*(err*E))/10 - √(rep*(V+I)))
  have b := sq_sqrt (show 0 ≤ 2*(err*E) by unfold err; positivity)
  have c := sq_sqrt (show 0 ≤ rep*(V+I) by unfold rep; positivity)
  unfold err rep at *
  linarith only [a,s,b,c,u,m,e]

/-- Aggregate the raw harmonic charges using the movement estimate (eq:blockprice). -/
lemma budget_bound (m : 0 ≤ M) (i : 0 ≤ I) (j : 0 ≤ J) (v : 0 ≤ V) (e : 0 ≤ E)
    (u : I ≤ 4*M) (w : J ≤ 4*M) (p : I+J ≤ 2417/1000*(2*M) + (1/3)*(2*Z))
    (s : √K ≤ √J+√V) (l : √V ≤ √(2*(err*E)) + √(rep*(V+I))) (d : C ≤ I+V+K) :
    C ≤ 2*(34/10*M + 1/100*E + Z/3) := by
  have a := (sqrt_le_iff.mp s).2
  have b := sq_nonneg (45/100*√J - √V)
  have g := move_bound m i v e u l
  linarith only [d,p,a,b,g,sq_sqrt j,sq_sqrt v,w,m,e]

/-- Pay for the two tests at the raw weights (eq:blockprice). -/
lemma settle_budget (m : 0 ≤ M) (e : 0 ≤ E) (z : 0 ≤ Z)
    (c : C ≤ 2*(34/10*M + 1/100*E + Z/3))
    (u : 2*T ≤ C) (w : 2*B ≤ C + Z₀) :
    lam*(3/2*B+(big-3/2)*T) + big*(1-keep)*E ≤
      3/2*(c₀*M + lam/2*Z₀) + (big-θ)*lam/2*(E+Z) := by
  unfold lam big keep θ c₀
  linarith only [u,w,c,m,e,z]

variable [Field F] (S : Scan F ι)

/-- Harmonic incidence estimate on raw readings (eq:blockprice). -/
def Travel : Prop :=
  ∀ (H : Op ι) (a : 0 ≤ H) (Q : Scheme), Book Q a S →
    √(Q.avg (variety Q a S)) ≤ √(2*(err * energy S H)) +
      √(rep * (Q.avg (variety Q a S) + Q.avg (intra Q a S)))

/-- Obtain the raw block funding condition from harmonic movement (eq:blockprice). -/
theorem funded (r : Travel S) : Funded S := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S
  obtain ⟨i,j⟩ := separate V p S k
  obtain ⟨u,w⟩ := mean_prices V p S k
  have m := Ramp.var_pos S p
  have en := Ramp.en_pos S p
  have t := budget_bound m (Ramp.Grid.nonneg _ (intra_nn V p S))
    (Ramp.Grid.nonneg _ (self_nn' V p S))
    (Ramp.Grid.nonneg _ (variety_nn V p S)) en i j (Harmonic.joint V p S k) (move_cap V p S)
    (r B p V k) (cost_bound V p S)
  simpa only [pow_two] using settle_budget m en (drift_nn S B p) t u w

#print axioms budget_bound
#print axioms funded
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
