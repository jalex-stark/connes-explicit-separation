import Connes.GapFormal.Hybrid

/-! Dinur/paper/hybrid.tex and segment.tex. Discharge the old-input
identifications and hybrid checks on the actual four-role comparison table. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath BridgeJoin BridgeHybrid BridgeClosed
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {D U V C : Type} [DecidableEq U] [DecidableEq V] [DecidableEq C] {m K n : ℕ} [NeZero K]
    (P : Reader D U V) (f : Bits m → Bits m → U → C) (g : Bits m → Bits m → V → C)
    (W : Family (m+m) K n)
    [DecidableEq ((Bits (m+m) → Bool) × HybridTag m U V C)]

/-- The actual tag equality implies each of the five consistency checks (sec:usesquare). -/
theorem closed_checks :
    let E := hybridBoard P f g
    let bad := (closedTrial P f g W).bad
    E.hybrid.Checks (bad r1 c1) (bad r2 c2) (bad (r4 ()) c1) (bad r2 (c4 ()))
      (bad (r4 ()) (c4 ())) := by
  let E := hybridBoard P f g
  let T := hybridTrial (K:=K) P f g
  let bad := (closedTrial P f g W).bad
  have pass {x y a b} (h : bad x y a b = false) : T.left x y a = T.right x y b :=
    (view_test W Prod.fst Prod.fst T (x:=x) (y:=y) (a:=a) (b:=b) h).2
  refine E.checks.mono ?_ ?_ ?_ ?_ ?_
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.row1 a = E.col1 b := Sum.inl.inj (Option.some.inj (pass h'))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.row2 a = E.col2 b := Sum.inl.inj (Sum.inr.inj (Option.some.inj (pass h')))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.hybrid.l4 a = E.hybrid.copy1 b :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h'))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.hybrid.copy2 a = E.hybrid.r4 b :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h')))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.left44 a = E.right44 b :=
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h')))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)

variable [Fintype D] [Fintype U] [Fintype V] (old : Bits m → Bits m → U → V → Bool)
    {b h j r t : ℕ} {v : ℝ}

/-- Match the half-string simulation on the first path exactly (sec:usesquare). -/
def closed_match (K : ℕ) (cmp : ∀ x y a b, old x y a b = true ↔ f x y a = g x y b) :
    Matches (hybridBoard P f g) (freeGame old) (gridOf (K:=K) Prod.fst Prod.fst) (dot (m+m)) :=
  Matches.ofHalves (halves m) (fun _ => rfl) (fun _ => rfl) (uniform_law old) cmp
    (dot_symm _) (dot_inj _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Closed bound on the concrete verifier with no game-theoretic premises beyond the old finite
value and its comparison representation (sec:usesquare). -/
theorem closed_prices (hn : 0 < n)
    (cmp : ∀ x y a b, old x y a b = true ↔ f x y a = g x y b)
    (hq : (freeGame old).qValue ≤ v) (hu : v < 1) :
    let z := (Rates.bits b b h j r 2 t 2).closedPrice (bias K n)
    Prices b h j r 2 (depth t r) (depth 2 2) (closedTrial P f g W)
      (z^2 / (1-v+z^2)) := by
  intro z s hs
  exact closed_score W hn (roles Unit _) (r4 ()) (c4 ()) (fit_closed _ b h j r t)
    (hybridBoard P f g) (freeGame old) (gridOf Prod.fst Prod.fst)
    (closed_match P f g old K cmp) hq hu (view_agrees W _ _ (hybridTrial P f g))
    (closed_checks P f g W) hs

#print axioms closed_checks
#print axioms closed_match
#print axioms closed_prices
end MIPStar.GapFormal.Affine
