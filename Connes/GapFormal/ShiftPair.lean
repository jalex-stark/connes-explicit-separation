import Connes.GapFormal.FactorsCost

/-! Dinur/paper/costexpose.tex, eq:nu. During a transition only the current
coordinate carries the change of law. It survives erasures at all other indices. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Independent hiding Sample
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
set_option maxHeartbeats 900000

variable {n : ℕ} {X Y A B ι κ : Type} {i j : Fin n}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  (G : Game X Y A B) (ψ : ι × κ → ℂ) (w : X → Y → ℝ)
  {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Unnormalized mass of one common value at the shifted law (eq:nu). -/
def shifted (i : Fin n) (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) : ℝ :=
  expect (copies n G) fun z => w (z i).1 (z i).2 * pair ψ (M z) (N z)

/-- Evaluate the shifted mass by resampling the tilted coordinate (eq:nu). -/
lemma shifted_rows (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect (copies n G) (fun z => avg G (fun x y => w x y * pair ψ (row i M z x) (col i N z y))) =
      shifted G ψ w i M N := by
  simpa only [hL.row_eq, hR.col_eq, update_self, shifted] using
    resample (copies n G) (fun _ => ht) i (fun z => w (z i).1 (z i).2 * pair ψ (M z) (N z))

/-- Applying the first flag away from the tilted position preserves its mass (eq:nu). -/
lemma shifted_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (M : Sample n X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    shifted G ψ w i (firstFlag (copies n G) l M) N = shifted G ψ w i M N := by
  let R (z : Sample n X Y) := w (z i).1 (z i).2 • N z
  have hr (j) (hj : j ∈ l) : RightAt j R := by
    intro z x x' y
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp only [R,update_of_ne ne,h j hj z x x' y]
  simpa only [shifted,joint,R,pair_smul_r] using joint_first (copies n G) ψ (fun _ => ht) l M hr

/-- Averaging another right coordinate preserves the tilted mass (eq:nu). -/
lemma shifted_erase [Nonempty Y] (ht : G.total ≠ 0) (ne : j ≠ i)
    (h : LeftAt i M) (N : Sample n X Y → Op κ) :
    shifted G ψ w j M (eraseR (copies n G) i N) = shifted G ψ w j M N := by
  let L (z : Sample n X Y) := w (z j).1 (z j).2 • M z
  have hl : LeftAt i L := by
    intro z x y y'
    simp only [L,update_of_ne ne,h z x y y']
  simpa only [shifted,joint,L,pair_smul_l] using joint_eraseR (copies n G) ψ (fun _ => ht) hl N

end MIPStar.GapFormal.Signal
