import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.Risk
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TileMask
import Connes.HalfGap.Game.Translation
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.WideCoarse

/-! costfree.tex eq:fourier. The exact branch vectors with counting measure on r. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tile
open Signal (Draw)
open ScalePrice.Incidence (Pairing flag)
open ScalePrice.Tile (parseval involution)
open Incidence hiding price
open Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)
variable (P : Pairing F V) [DecidableEq V]

omit [Fintype F] in
/-- Use Parseval to recover the sum over individual translated differences (eq:fourier). -/
lemma restore_array :
    S.cubeMean (grid P L R) P.twist v unif =
      (U V).E (fun k => ∑ j, N₂ (difference L R S v P k j)) := by
  change (U V).E (fun k => (U V).E (fun x => cost P S v (grid P L R) x k)) = _
  refine Draw.cong _ fun k => ?_
  simp only [array,parseval]
variable (D : Design F V)

end MIPStar.GapFormal.HalfGap.Tile
end

/-! Cost of the data changes at the actual prompts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)

def fee (x : Charges) :=
  √2*√x.data + (2.92*√x.mirror + √(2*(x.joint+(√x.joint+√x.spin)^2)))

section
variable {Q V I C A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B ι)
    (R : Fin 3 → Projectors B ι) (v : ι → ℂ)
variable {J X D M R}

omit [Fintype I] in
/-- Identify the abstract recovery payment with the four physical costs (sec:packed). -/
lemma statement (hm : Apart J M) (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    North.bill T.toTags J (group X T.spin) D v (group M T.twin)
      (fun i => group (R i) T.twin) = fee (ScalePrice.Panel.fees T J X D M R v) := by
  simp only [North.bill,North.jointPrice,refsJ,refsX,readout v hm,readout v (hr _),
    readout v (gr _)]
  rfl
end
variable {Q V I C A B ι κ τ : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ)
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B κ)
    (R : Fin 3 → Projectors B κ) (v : τ → ℂ)

omit [Fintype I] in
/-- Bound the averaged recovery penalty by the combined local price (sec:packed). -/
lemma bound (h : Opposite l r) :
    √((U V).E (ScalePrice.Passage.charge T.toTags (pvm r D) v (pvm l J) (pvm l (group X T.spin)))) ≤
      fee (side l r T J X D M R v) := by
  have a := split_sides l r J M h
  have b := split_sides l r X M h
  have c := fun i => split_sides l r J (R i) h
  have d := fun i => split_sides l r X (R i) h
  rw [← lift_group,side,← statement T v a c d]
  exact North.recover T.toTags v (split_sides l r J D h)
    ((split_sides l r X D h).coarseL T.spin) (a.coarseR T.twin)
    (b.coarsen T.spin T.twin) (fun i => (c i).coarseR T.twin)
    (fun i => (d i).coarsen T.spin T.twin)

end MIPStar.GapFormal.HalfGap.Panel
end

/-! Symmetrize the two input arrays by opposite-side commutation. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
variable {V C ι : Type} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq ι]
    {M N : Projectors C ι} (h : Apart M N)
    (x y : ι → ℂ)
include h

lemma switch (a : C) : ip (M.E a *ᵥ x) (N.E a *ᵥ y) = ip (M.E a *ᵥ y) (N.E a *ᵥ x) := by
  rw [ip_sym,ip_adj,proj_star,commute_vec x (h a a).symm,ip_adj',proj_star]

lemma exchange :
    mass (fun c => M.E c *ᵥ x-N.E c *ᵥ y) =
    mass (fun c => M.E c *ᵥ y-N.E c *ᵥ x) := by
  simp only [mass,sq_sub,sum_sub_distrib,sum_add_distrib,ScalePrice.Travel.total,switch h x y]
  rw [add_comm (N₂ x)]

lemma half : mass (fun c => M.E c *ᵥ ((1/2:ℝ) • (x+y)) -
        N.E c *ᵥ ((1/2:ℝ) • (x+y))) ≤ mass (fun c => M.E c *ᵥ y-N.E c *ᵥ x) := by
  have b := (middle (fun c => M.E c *ᵥ x-N.E c *ᵥ y)
    (fun c => M.E c *ᵥ y-N.E c *ᵥ x)).2
  rw [exchange h x y,add_self_div_two] at b
  refine le_trans (le_of_eq (congrArg mass (funext fun c => ?_))) b
  simp only [midpoint,Pi.smul_apply,Pi.add_apply,mulVec_smul,mulVec_add]
  module

omit h in
lemma ordered {A B : V → Projectors C ι} (g : ∀ s, Apart (A s) (B s))
    (p q : V → ι → ℂ) :
    length (see A (midpoint p q)) (see B (midpoint p q)) ≤ length (see A q) (see B p) := by
  exact sqrt_le_sqrt (sum_le_sum fun s _ => half (g s) (p s) (q s))

end MIPStar.GapFormal.HalfGap.North
end

/-! Charge the merged summary comparison once, with independent private tapes. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    {P : Projectors A ι} {D : Projectors B ι} (v : ι → ℂ)
    {J : Projectors A ι} {L : Projectors B ι} {X Y : Projectors V ι}
    (hd : Apart P D) (hj : Apart J D) (hx : Apart X D)
    (hl : Apart L P) (hy : Apart Y P) (e : Apart J L) (h : Apart J Y)
    (p : Apart X L) (q : Apart X Y)

omit [AddCommGroup V] [DecidableEq ι] [DecidableEq V] [DecidableEq C] in
lemma path {a b c d : V → C → ι → ℂ} {x y z : ℝ} (ab : length a b ≤ √2*y)
    (cb : length c b = √2*x) (dc : length d c ≤ √2*z) :
    length a d ≤ √2*(x+y+z) := by
  have r := triangle a b d
  have s := triangle d c b
  rw [reverse d b] at s
  linarith only [r,s,ab,cb,dc]
include hd hj hx hl hy e h p q

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
theorem junction_one (k l : V) :
    √(∑ s, risk (shift T f J X k s) (shift S g L Y l s)
      (midpoint (dataVector S P v) (dataVector T D v) s) mismatch) ≤
    √(merged T S f g P D v) + √(ScalePrice.Passage.charge T D v J X k) + √(ScalePrice.Passage.charge S P v L Y l) := by
  have a := path (endpoint T f v hj hx k)
    (ScalePrice.Passage.both T S f g v hd) (endpoint S g v hl hy l)
  have b := shifted_apart T S f g e h p q k l
  have m := (ordered b (dataVector S P v) (dataVector T D v)).trans a
  rw [across _ b] at m
  exact le_of_mul_le_mul_left m (by positivity : (0:ℝ) < √2)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
theorem junction_mean :
    √(testLoss (shift T f J X) (shift S g L Y)
      (midpoint (dataVector S P v) (dataVector T D v))) ≤
    √(merged T S f g P D v) +
      √((U V).E (ScalePrice.Passage.charge T D v J X)) + √((U V).E (ScalePrice.Passage.charge S P v L Y)) :=
  pair (U V) (U V) (sqrt_nonneg _) (charge_nn T D v J X) (charge_nn S P v L Y)
    (junction_one T S f g v hd hj hx hl hy e h p q)

end MIPStar.GapFormal.HalfGap.North
end

/-! Only one copy of the merged comparison occurs in the old loss. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Cost of the merged comparison in the first cell (sec:packed). -/
def score := event v Zed.row1 Zed.col1 (test11 T S)

/-- Recovery charges for the first player (sec:packed). -/
def localA := normal T J Zed.row2 Zed.col1 M R v

/-- Recovery charges for the opposite player (sec:packed). -/
def localB := inverse S L Zed.col2 Zed.row1 N H v

def old := North.testLoss
  (shift T.toTags T.report (pvm lft J) (pvm lft (group Zed.row2 T.spin)))
  (shift S.toTags S.report (pvm rgt L) (pvm rgt (group Zed.col2 S.spin)))
  (North.midpoint (dataVector S.toTags (pvm lft Zed.row1) v)
    (dataVector T.toTags (pvm rgt Zed.col1) v))

lemma cross :
    √(old T S Zed v J L) ≤ √(score T S Zed v) +
    fee (localA T Zed v J M R) + fee (localB S Zed v L N H) := by
  have a := Actor.apart (ι:=ι) (κ:=κ)
  have b := Actor.opp _ _ a
  let X := group Zed.row2 T.spin
  let Y := group Zed.col2 S.spin
  have w := North.junction_mean T.toTags S.toTags T.report S.report v
    (split_sides _ _ Zed.row1 Zed.col1 a) (split_sides _ _ J Zed.col1 a)
    (split_sides _ _ X Zed.col1 a) (split_sides _ _ L Zed.row1 b)
    (split_sides _ _ Y Zed.row1 b) (split_sides _ _ J L a)
    (split_sides _ _ J Y a) (split_sides _ _ X L a) (split_sides _ _ X Y a)
  have p := bound _ _ T J Zed.row2 Zed.col1 M R v a
  have q := bound _ _ S L Zed.col2 Zed.row1 N H v b
  rw [normal_eq] at p
  rw [inverse_eq] at q
  rw [merged,played] at w
  exact w.trans (add_le_add (add_le_add le_rfl p) q)

end MIPStar.GapFormal.HalfGap.Panel
end

/-! Weighted Cauchy for the seven square comparisons. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)

/-- Sum of the seven squared prices divided by their integer weights (sec:packed). -/
def squareDivisor : ℝ :=
  (4.0409085)^2/(8*27) +
  ((4.0409085)^2/(64*27) +
  ((4.0409085)^2/(64*9) +
  ((4.0409085)^2/(64*27) +
  ((4.0409085)^2/(8*27) +
  ((4.0409085)^2/(18*27) +
  ((4.0409085)^2/(18*9)))))))
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

def blade := Tile.budget G P (word T S) (word S T) Zed v

/-- Weighted loss on the seven square comparisons (sec:packed). -/
def squareMass :=
  (8*27)*Tile.e12 (word T S) (word S T) Zed v +
  ((64*27)*Tile.e32 G P (word T S) (word S T) Zed v +
  ((64*9)*Tile.e31 G P (word T S) (word S T) Zed v +
  ((64*27)*Tile.e33 G P (word T S) (word S T) Zed v +
  ((8*27)*Tile.e13 (word T S) (word S T) Zed v +
  ((18*27)*Tile.e23 (word T S) (word S T) Zed v +
  ((18*9)*Tile.e21 (word T S) (word S T) Zed v))))))

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq V] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
/-- Apply weighted Cauchy to pay for the Fourier comparison (sec:packed). -/
lemma squarePaid :
    Paid (blade T S Zed v G P) (squareMass T S Zed v G P) squareDivisor := by
  have a12 : 0 ≤ Tile.e12 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b12 := Paid.single (by norm_num : (0:ℝ) < 8*27) a12 (le_refl (4.0409085))
  have a32 : 0 ≤ Tile.e32 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b32 := Paid.single (by norm_num : (0:ℝ) < 64*27) a32 (le_refl (4.0409085))
  have a31 : 0 ≤ Tile.e31 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b31 := Paid.single (by norm_num : (0:ℝ) < 64*9) a31 (le_refl (4.0409085))
  have a33 : 0 ≤ Tile.e33 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b33 := Paid.single (by norm_num : (0:ℝ) < 64*27) a33 (le_refl (4.0409085))
  have a13 : 0 ≤ Tile.e13 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b13 := Paid.single (by norm_num : (0:ℝ) < 8*27) a13 (le_refl (4.0409085))
  have a23 : 0 ≤ Tile.e23 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b23 := Paid.single (by norm_num : (0:ℝ) < 18*27) a23 (le_refl (4.0409085))
  have a21 : 0 ≤ Tile.e21 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b21 := Paid.single (by norm_num : (0:ℝ) < 18*9) a21 (le_refl (4.0409085))
  simp only [blade,Tile.budget,Tile.payment,BridgePath.bill,zero_add]
  exact b12.plus (b32.plus (b31.plus (b33.plus (b13.plus (b23.plus (b21))))))

end MIPStar.GapFormal.HalfGap.Panel
end

/-! The two dual reference prices by a determinant bound. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)

def rate (a b t : ℝ) := 2/a+(2.92^2/b+t)

lemma ref_paid {x y c d t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) (hd : 0 < d)
    (ht : 0 < t) (hj : 0 < c*t-4) (bound : 4 ≤ (c*t-4)*(d*t-2)) :
    Paid (√(2*(x+(√x+√y)^2))) (c*x+d*y) t := by
  have r : 0 ≤ c*x+d*y := by positivity
  refine ⟨r,ht.le,?_⟩
  rw [← sqrt_mul r]
  apply sqrt_le_sqrt
  have aux := sq_nonneg ((c*t-4)*√x-2*√y)
  have e := mul_le_mul_of_nonneg_right bound hy
  apply le_of_mul_le_mul_left _ hj
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy] at aux
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [aux,e]

lemma weighted {x : Charges} (h : x.Valid) {a b c d t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) (hj : 0 < c*t-4)
    (bound : 4 ≤ (c*t-4)*(d*t-2)) :
    Paid (fee x) (x.due a b c d) (rate a b t) := by
  have e := Paid.single ha h.1 (le_refl (√2))
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at e
  rw [Charges.due,add_assoc (b*x.mirror)]
  exact e.plus ((Paid.single hb h.2.1 (le_refl 2.92)).plus
    (ref_paid h.2.2.1 h.2.2.2 hc hd ht hj bound))

def chargeRate : ℝ :=
  1^2/(8*9)+rate (18*9) (18*15) 0.048482111+rate (32*8) (32*8) 0.043046707

lemma amount_bound : chargeRate ≤ 3120.52/16384 := by norm_num [chargeRate,rate]

end MIPStar.GapFormal.HalfGap.Panel
end

/-! Data and square costs before applying the joint recovery bound. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

def amountA := (localA T Zed v J M R).due (18*9) (18*15) (18*6) (18*6)

def amountB := (localB S Zed v L N H).due (32*8) (32*8) (32*4) (27*4)

def subtotal := (8*9)*score T S Zed v + amountA T Zed v J M R + amountB S Zed v L N H

def mass := squareMass T S Zed v G P + subtotal T S Zed v J L M N R H

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [Fintype V] in
lemma data_paid :
    Paid (√(score T S Zed v) + fee (localA T Zed v J M R) + fee (localB S Zed v L N H))
      (subtotal T S Zed v J L M N R H) chargeRate := by
  have a := valid_normal T J Zed.row2 Zed.col1 M R v
  have b := valid_inverse S L Zed.col2 Zed.row1 N H v
  have c : 0 ≤ score T S Zed v := event_nn _ _ _ _
  have pa := weighted a (a:=18*9) (b:=18*15) (c:=18*6) (d:=18*6) (t:=0.048482111)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have pb := weighted b (a:=32*8) (b:=32*8) (c:=32*4) (d:=27*4) (t:=0.043046707)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have pc := Paid.single (by norm_num : (0:ℝ) < 8*9) c (le_refl 1)
  rw [one_mul] at pc
  exact (pc.plus pa).plus pb

lemma old_cost : old T S Zed v J L ≤ subtotal T S Zed v J L M N R H * (3120.52/16384) :=
  (data_paid T S Zed v J L M N R H).close (cross T S Zed v J L M N R H) amount_bound

lemma square_rate : squareDivisor ≤ 5453.195/16384 := by norm_num [squareDivisor]

end MIPStar.GapFormal.HalfGap.Panel
end

/-! Identify the invariant-array displacement cost with the Fourier square. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}
local notation "lSeed" => dataVector S.toTags (pvm lft Zed.row1) v
local notation "rSeed" => dataVector T.toTags (pvm rgt Zed.col1) v
local notation "lMove" => group Zed.row2 T.spin
local notation "rMove" => group Zed.col2 S.spin
local notation "moveBoth" => North.motion lMove rMove P.twist

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
lemma square_cost :
    (U V).E (fun k => North.mass (lSeed-North.applyShift moveBoth rSeed k)) ≤
    squareMass T S Zed v G P * (5453.195/16384) := by
  have l : lSeed = Tile.basisL (word T S) Zed v := by
    funext j
    change (group (pvm lft Zed.row1) S.seed).E j *ᵥ v = _
    rw [lift_group]
    rfl
  have r : rSeed = Tile.basisR (word S T) Zed v := by
    funext j
    change (group (pvm rgt Zed.col1) T.seed).E j *ᵥ v = _
    rw [lift_group]
    rfl
  have a := Tile.uniform G P (word T S) (word S T) Zed v
  rw [Tile.restore_array] at a
  rw [l,r]
  simp only [North.mass,Pi.sub_apply,North.applyShift,North.motion,move,obs_group]
  exact (squarePaid T S Zed v G P).close a square_rate

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
lemma branch_total :
    North.mass lSeed = N₂ v ∧ North.mass rSeed = N₂ v :=
  ⟨ScalePrice.Travel.total (group (pvm lft Zed.row1) S.seed) v,
    ScalePrice.Travel.total (group (pvm rgt Zed.col1) T.seed) v⟩

end MIPStar.GapFormal.HalfGap.Panel
end
