import Connes.GapFormal.PassChain

/-! sec:packed. Two independent fibers, with the merged charge twice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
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
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel

/-- Average a root comparison with one fixed term (sec:packed). -/
lemma fixed {A : Type} [Fintype A] (p : Draw A) {a : ℝ} {x y : A → ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, √(y i) ≤ a+√(x i)) :
    √(p.E y) ≤ a + √(p.E x) := by
  have e := p.triangle (fun _ => sq_nonneg a) hx
    (h:=y) (fun i => by rw [sqrt_sq ha]; exact (sqrt_le_iff.mp (h i)).2)
  rwa [Draw.const,sqrt_sq ha] at e

/-- Average over independent private draws on both sides (sec:packed). -/
lemma pair {A B : Type} [Fintype A] [Fintype B] (p : Draw A) (q : Draw B)
    {a : ℝ} {x : A → ℝ} {y : B → ℝ} {z : A → B → ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ i j, √(z i j) ≤ a+√(x i)+√(y j)) :
    √(p.E (fun i => q.E (z i))) ≤ a+√(p.E x)+√(q.E y) := by
  rw [add_right_comm a]
  refine fixed p (by positivity) hx ?_
  intro i
  rw [add_right_comm a]
  exact fixed q (by positivity) hy (h i)

variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Recovered comparison averaged over the two private tapes (sec:packed). -/
def averaged := (U V).E fun k => (U V).E (joined T S f g P v J L X Y k)

variable {P D J L X Y}
    (hd : Apart P D) (hj : Apart J D) (hx : Apart X D)
    (hl : Apart L P) (hy : Apart Y P) (e : Apart J L) (h : Apart J Y)
    (p : Apart X L) (q : Apart X Y)

include hd hj hx hl hy e h p q in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Charge the averaged comparison to the merged and endpoint costs (sec:packed). -/
theorem averaged_le :
    √(averaged T S f g P v J L X Y) ≤
      2*√(merged T S f g P D v) + √((U V).E (charge T D v J X)) +
        √((U V).E (charge S P v L Y)) :=
  pair (U V) (U V) (by positivity) (charge_nn T D v J X)
    (charge_nn S P v L Y) (junction T S f g v hd hj hx hl hy e h p q)

#print axioms pair
#print axioms averaged_le
end MIPStar.GapFormal.ScalePrice.Passage
