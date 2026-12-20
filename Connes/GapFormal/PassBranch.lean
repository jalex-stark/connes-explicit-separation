import Connes.GapFormal.PassPrior

/-! costshift.tex. Counting measure on the shared branch, uniform over two tapes and seed. -/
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
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)
variable (D : Projectors B κ) {δ : ℝ}
local notation "K₀" => V × V × V

/-- Evaluate recovered loss for a seed and two private tapes on one branch (sec:freegame). -/
def evaluate (w : V → V → ι × κ → ℂ) (t : K₀) (r : V) :=
  result T S f g J L X Y (w r t.2.2) t.2.2 t.1 t.2.1

/-- Average the counting sum over branches with uniform seed and private tapes (sec:freegame). -/
def run (w : V → V → ι × κ → ℂ) :=
  (U (K₀)).E fun t => ∑ r, evaluate T S f g J L X Y w t r

/-- Right seed projector applied to the shared vector (sec:freegame). -/
def basis (r : V) := ((1 : Op ι) ⊗ₖ coarse D T.seed r) *ᵥ v

/-- Move the seed branch to the newly sampled seed (sec:freegame). -/
def shiftedBranch (r : V) := shiftedVector X Y p (basis T v D r) r

/-- A pointwise lower bound passes to expectation (sec:freegame). -/
lemma lower {A : Type} [Fintype A] (μ : Draw A) {b : ℝ} {x : A → ℝ}
    (h : ∀ a, b ≤ x a) : b ≤ μ.E x :=
  (μ.const b).symm.le.trans (μ.mono h)

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Use the old game gap independently on each shared branch (sec:freegame). -/
lemma private_gap (h : Prior T.ask S.ask f g δ) (r : V) :
    δ*N₂ v ≤ (U (K₀)).E fun t =>
      result T S f g J L X Y (shiftedVector X Y p v r t.2.2) t.2.2 t.1 t.2.1 := by
  simp only [Wire.uniform_prod,← coupling (d:=d) (e:=e)]
  let b := before T S f g J L X Y p d e v r
  have j (k l : V) : δ*N₂ v ≤ (U V).E (fun s => b s k l) :=
    h v (privateRead T J X p d r k) (privateRead S L Y p e r l)
  have a := lower (U V) fun k => lower (U V) (j k)
  have z (φ : V → V → V → ℝ) :
      (U V).E (fun k => (U V).E fun l => (U V).E fun s => φ s k l) =
      (U V).E (fun s => (U V).E fun k => (U V).E fun l => φ s k l) := by
    rw [Draw.flip (f:=fun s k => (U V).E fun l => φ s k l)]
    exact Draw.cong _ fun k => Draw.flip _ _ _
  refine a.trans (le_of_eq ?_)
  change _ = (U V).E (fun k => (U V).E fun l => (U V).E fun s => b s (s+k) (s+l))
  rw [z b,z (fun s k l => b s (s+k) (s+l))]
  refine Draw.cong _ fun s => ?_
  simp only [← Equiv.coe_addLeft,Wire.uniform_equiv]
  exact (Wire.uniform_equiv (Equiv.addLeft s) (fun k => (U V).E (b s k))).symm

#print axioms private_gap
end MIPStar.GapFormal.ScalePrice.Passage
