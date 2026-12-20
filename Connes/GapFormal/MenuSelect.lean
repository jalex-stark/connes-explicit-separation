import Connes.GapFormal.MenuRole

/-! sec:packed. Each player can fix one private alias per prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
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
open Panel (Face word)

/-- Exhibit a valid Alice question (sec:packed). -/
instance : Nonempty Alice := ⟨⟨.one,⟨0,by decide⟩⟩⟩
/-- Exhibit a valid Bob question (sec:packed). -/
instance : Nonempty Bob := ⟨⟨.one,⟨0,by decide⟩⟩⟩

/-- Every Alice role has an alias (sec:packed). -/
lemma positiveA (x : AKey) : 0 < countA x := by cases x <;> simp [countA]
/-- Every Bob role has an alias (sec:packed). -/
lemma positiveB (x : BKey) : 0 < countB x := by cases x <;> simp [countB]

variable {X Y : Type} [Fintype X] [Fintype Y] (m : X → ℕ) (n : Y → ℕ)

/-- Choose one alias per role whose weighted cost is no larger than the original sum
(sec:packed). -/
lemma select (hm : ∀ x, 0 < m x) (v : (Σ x, Fin (m x)) → ℝ) :
    ∃ i : ∀ x, Fin (m x), ∑ x, m x * v ⟨x,i x⟩ ≤ ∑ a, v a := by
  have h (x : X) : ∃ i : Fin (m x), ∀ j : Fin (m x), v ⟨x,i⟩ ≤ v ⟨x,j⟩ := by
    obtain ⟨i,_,he⟩ := exists_min_image univ (fun j : Fin (m x) => v ⟨x,j⟩)
      ⟨⟨0,hm x⟩,mem_univ _⟩
    exact ⟨i, fun j => he j (mem_univ j)⟩
  choose i hi using h
  refine ⟨i,?_⟩
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun x _ => ?_
  have h' := sum_le_sum (s:=univ) fun j _ => hi x j
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h'

/-- Fix aliases on both sides at no increase in weighted cost (sec:packed). -/
lemma select_pair (hm : ∀ x, 0 < m x) (hn : ∀ y, 0 < n y)
    (v : (Σ x, Fin (m x)) → (Σ y, Fin (n y)) → ℝ) :
    ∃ (i : ∀ x, Fin (m x)) (j : ∀ y, Fin (n y)),
      ∑ x, ∑ y, m x * (n y : ℝ) * v ⟨x,i x⟩ ⟨y,j y⟩ ≤ ∑ a, ∑ b, v a b := by
  obtain ⟨i,hi⟩ := select m hm (fun a => ∑ b, v a b)
  obtain ⟨j,hj⟩ := select n hn (fun b => ∑ x, m x * v ⟨x,i x⟩ b)
  refine ⟨i,j,le_trans ?_ hi⟩
  simp only [mul_sum] at hj ⊢
  rw [sum_comm,sum_comm (f:=fun b x => m x * v ⟨x,i x⟩ b)] at hj
  refine le_trans (le_of_eq ?_) hj
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

#print axioms select_pair
end MIPStar.GapFormal.ScalePrice.Tableau
