import Connes.GapFormal.PanelMoney

/-! sec:packed. Local fee with the four ordered-pair weights. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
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
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)

namespace Charges

/-- Require all four comparison charges to be nonnegative (sec:packed). -/
def Valid (x : Charges) := 0 ≤ x.data ∧ 0 ≤ x.mirror ∧ 0 ≤ x.joint ∧ 0 ≤ x.spin

/-- Weight the four charges by their ordered prompt multiplicities (sec:packed). -/
def due (x : Charges) (a b c d : ℝ) :=
  a*x.data + (b*x.mirror + c*x.joint + d*x.spin)

/-- Squared coefficient allowance from the four weighted comparisons (sec:packed). -/
def divisor (a b c d : ℝ) :=
  (2415/1000)^2/a + (3^2/b + 2^2/c + (1415/1000)^2/d)

/-- Pay for the combined root price using the given positive weights (sec:packed). -/
lemma paid {x : Charges} (h : Valid x) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Paid x.total (x.due a b c d) (divisor a b c d) := by
  have h₂ : √2 ≤ 1415/1000 := by rw [sqrt_le_iff]; norm_num
  exact (Paid.single ha h.1 (by linarith only [h₂] : 1+√2 ≤ 2415/1000)).plus
    (((Paid.single hb h.2.1 (le_refl 3)).plus
      (Paid.single hc h.2.2.1 (le_refl 2))).plus
      (Paid.single hd h.2.2.2 h₂))

end Charges
variable {Q V I C A B ι κ τ : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ)
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B κ)
    (R : Fin 3 → Projectors B κ) (v : τ → ℂ)

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- The physical forward charges are nonnegative (sec:packed). -/
lemma valid_normal (u : ι × κ → ℂ) : (normal T J X D M R u).Valid := by
  simp only [Charges.Valid,normal]
  exact ⟨event_nn _ _ _ _,event_nn _ _ _ _,sum_nonneg fun _ _ => event_nn _ _ _ _,
    sum_nonneg fun _ _ => event_nn _ _ _ _⟩

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- The physical reversed charges are nonnegative (sec:packed). -/
lemma valid_inverse (u : κ × ι → ℂ) : (inverse T J X D M R u).Valid := by
  simp only [Charges.Valid,inverse]
  exact ⟨event_nn _ _ _ _,event_nn _ _ _ _,sum_nonneg fun _ _ => event_nn _ _ _ _,
    sum_nonneg fun _ _ => event_nn _ _ _ _⟩

#print axioms Charges.paid
#print axioms valid_normal
#print axioms valid_inverse
end MIPStar.GapFormal.ScalePrice.Panel
