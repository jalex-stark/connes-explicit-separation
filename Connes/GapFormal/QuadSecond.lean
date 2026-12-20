import Connes.GapFormal.QuadQuadratic
import Connes.GapFormal.QuadWhole

/-! costpacked.tex sec:packed. The 100-bit and 98-bit independent powers. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {F : Type} [Field F]

variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)
variable [Fintype F] [DecidableEq F]
variable {A B E Y : Type} [AddCommGroup E] [Fintype E]
  [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (e : Projection F E Y)
  {δ r v : ℝ} {G : Game X Y A B}


omit [Field F] [DecidableEq F] [AddCommGroup C] in
/-- Count the short addresses for an output projection of the specified width (sec:packed). -/
lemma short_size (q : Fintype.card F = 1024) {k : ℕ} (n : Fintype.card C = 2^k) :
    Fintype.card (Address (Fin 2) F C) = 2^(k+90) := by
  rw [address_card,Fintype.card_fin,q,n,pow_add 2 k 90]
  norm_num [Nat.choose]

omit [Field F] [DecidableEq F] in
/-- The short quadratic domain has exactly two to the thirtieth sites (sec:packed). -/
lemma sites_size (q : Fintype.card F = 1024) :
    Fintype.card (Site (Fin 2) F) = 2^30 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,q]
  norm_num

/-- The power used before the overfull exceptions (sec:packed). -/
theorem second (q : Fintype.card F = 1024) (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-1/24000) :
    (powered d e (Fin 2) G).qValue ≤ 49/2000 := by
  refine quadratic (M:=Fin 2) d e g cmp ht hq (by norm_num)
    (r:=24/25) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

/-- Sharper value at the published input gap (sec:packed). -/
theorem second_packed (q : Fintype.card F = 1024) (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-20986/100000/4900) :
    (powered d e (Fin 2) G).qValue ≤ 2373/100000 := by
  refine quadratic (M:=Fin 2) d e g cmp ht hq (by norm_num)
    (r:=24/25) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

#print axioms short_size
#print axioms sites_size
#print axioms second
#print axioms second_packed
end MIPStar.GapFormal.Power
