import Connes.Dinur.BridgeHybrid.Closed
import Connes.Dinur.BridgeWalsh.Game
import Connes.Dinur.BridgeWalsh.One
import Connes.Dinur.BridgePath.Normalize

/-!
The first character path and the closed comparison use the same strings.
Only the data in cell 12 are required to win the old game. No restriction
is imposed on the additional outcomes at the other endpoint.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeClosed
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.BridgeWalsh

variable {L M N A B X Y U V C ι κ : Type}

/-- The ambient group M indexes both the masks and full question strings.
The designated questions X and Y may come from arbitrary local codes. -/
structure Matches [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fintype M] [AddCommGroup M] [AddGroup N]
    (D : Closed A B X Y U V M M C) (G : Game X Y U V)
    (R : Grid L M N A B) (H : Twist M) where
  leftCode : Code M X
  rightCode : Code M Y
  first : leftCode.read = D.first
  last : rightCode.read = D.last
  law : ∀ x y, G.μ x y = unif x * unif y
  old : ∀ x y u v, G.V x y u v = true ↔ D.left x y u = D.right x y v
  symm : ∀ u w, H.bit u w = H.bit w u
  inj : Function.Injective H.bit
  ha : ∀ a u, (R.a a).bit u = H.bit u (D.row1 a).1
  hd' : ∀ b w, (R.d' b).bit w = H.bit w (D.col2 b).1
  hd : ∀ a w, (R.d a).bit w = H.bit w (D.row2 a).1
  ha' : ∀ b u, (R.a' b).bit u = H.bit u (D.col1 b).1

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Fintype M] [AddCommGroup M] [AddGroup N]
  {D : Closed A B X Y U V M M C} {G : Game X Y U V} {R : Grid L M N A B} {H : Twist M}

/-- Full strings may be pairs reindexed by an arbitrary equivalence.
Private unused halves are supplied by the two canonical codes. -/
def Matches.ofHalves [Nonempty X] [Nonempty Y] (e : M ≃ X × Y)
    (first : ∀ u, (e u).1 = D.first u) (last : ∀ u, (e u).2 = D.last u)
    (law : ∀ x y, G.μ x y = unif x * unif y)
    (old : ∀ x y u v, G.V x y u v = true ↔ D.left x y u = D.right x y v)
    (symm : ∀ u w, H.bit u w = H.bit w u) (inj : Function.Injective H.bit)
    (ha : ∀ a u, (R.a a).bit u = H.bit u (D.row1 a).1)
    (hd' : ∀ b w, (R.d' b).bit w = H.bit w (D.col2 b).1)
    (hd : ∀ a w, (R.d a).bit w = H.bit w (D.row2 a).1)
    (ha' : ∀ b u, (R.a' b).bit u = H.bit u (D.col1 b).1) :
    Matches D G R H :=
  ⟨(Code.first X Y).reindex e, (Code.second X Y).reindex e,
    funext first, funext last, law, old, symm, inj, ha, hd', hd, ha'⟩

def win (D : Closed A B X Y U V M M C) (G : Game X Y U V) (s t : M) (a : A) (b : B) : Bool :=
  G.V (D.first s) (D.last t) (D.row1 a).2 (D.col2 b).2

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

def front (D : Closed A B X Y U V M M C) (S : Board L A B ι κ) : Cell M A B ι κ :=
  ⟨S.row1, S.col2, fun a => (D.row1 a).1, fun b => (D.col2 b).1⟩

def back (D : Closed A B X Y U V M M C) (S : Board L A B ι κ) : Cell M A B ι κ :=
  ⟨S.row2, S.col1, fun a => (D.row2 a).1, fun b => (D.col1 b).1⟩

namespace Matches
variable (h : Matches D G R H) (S : Board L A B ι κ) {v : ℝ}
include h

theorem uniformBound (hval : G.qValue ≤ v) : UniformBound ι κ (win D G) v := by
  have t := (game_uniform (ι := ι) (κ := κ) G hval h.law h.leftCode h.rightCode).answers
    (fun a => (D.row1 a).2) (fun b => (D.col2 b).2)
  rw [h.first, h.last] at t
  exact t

variable [DecidableEq C]

theorem loss12 :
    D.hybrid.loss12 = fun a b => !((front D S).data (win D G) a b) :=
  D.loss12_eq G.V h.old

/-- The old-value obstruction on the actual first path, at arbitrary mass. -/
theorem cross (hval : G.qValue ≤ v) (hv : v ≤ 1) (ψ : ι × κ → ℂ) :
    Real.sqrt (1-v) * Real.sqrt (BridgeJoin.sq ψ) ≤
      Real.sqrt (event ψ S.row1 S.col2 D.hybrid.loss12) +
      Real.sqrt (S.cubeMean R H ψ unif) := by
  have t := Cell.closed (front D S) (back D S) H h.symm h.inj
    (h.uniformBound (ι := ι) (κ := κ) hval) hv ψ
  rw [Cell.chord_cube _ _ _ S R ψ rfl rfl rfl rfl h.ha h.hd' h.hd h.ha',
    ← h.loss12 S] at t
  exact t

theorem unit_cross (hval : G.qValue ≤ v) (hv : v ≤ 1) (ψ : ι × κ → ℂ)
    (hψ : BridgeJoin.sq ψ = 1) :
    Real.sqrt (1-v) ≤ Real.sqrt (event ψ S.row1 S.col2 D.hybrid.loss12) +
      Real.sqrt (S.cubeMean R H ψ unif) := by
  simpa only [hψ, Real.sqrt_one, mul_one] using h.cross S hval hv ψ

theorem normalized_cross (hval : G.qValue ≤ v) (hv : v ≤ 1) (ξ : ι × κ → ℂ)
    (hξ : 0 < BridgeJoin.sq ξ) :
    Real.sqrt (1-v) ≤ Real.sqrt (event (normalizeVec ξ) S.row1 S.col2 D.hybrid.loss12) +
      Real.sqrt (S.cubeMean R H (normalizeVec ξ) unif) :=
  h.unit_cross S hval hv (normalizeVec ξ) (sq_normalize hξ)

end Matches

#print axioms Matches.ofHalves
#print axioms Matches.uniformBound
#print axioms Matches.loss12
#print axioms Matches.cross
#print axioms Matches.unit_cross
#print axioms Matches.normalized_cross
end MIPStar.Connes.Dinur.BridgeClosed
