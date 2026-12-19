import Connes.Phase3Gap.ForkCost
import Connes.Phase3Gap.BranchCodec

/-! Apply a conditional report to columns of a payload after compressing
the rows. The commuting strategy keeps the same copy questions. In
finite dimensions an adjoint exchanges the players in the error test. -/
namespace MIPStar.Connes.Phase3Gap.Skiff
open Square Matrix AltPort Weft Bay
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def dual (c : Play n m) : Play m n where
  choices y := (List.finRange n).filter (fun x => decide (y ∈ c.choices x))
  check y x b a := c.check x y a b

theorem selected {c : Play n m} {x : Fin n} {y : Fin m} :
    x ∈ (dual c).choices y ↔ y ∈ c.choices x := by
  simp [dual]

def game (c : Play n m) (s : Code m n) : Play n m where
  choices := c.choices
  check x y a b := (play (dual c) s).check y x b a

variable {c : Play n m} {s : Code m n}

theorem good (s : Code m n) (h : Double.Good c) : Double.Good (game c s) := by
  obtain ⟨E,_,_,_,S,hs⟩ := h
  refine ⟨E,inferInstance,inferInstance,inferInstance,S,?_⟩
  rintro x (y|i) a b e
  swap
  · exact hs x (.inr i) a b e
  apply hs
  change (dual c).check y x b a = false
  change (play (dual c) s).check y x b a = false at e
  simp only [play] at e
  split at e
  · exact e
  · split at e
    · exact (Bool.or_eq_false_iff.mp e).2
    · contradiction

def view (s : Code m n) (S : Bundle.Relation m) : Bundle.Relation m :=
  fun y b b' => if (s y).isSome then report s y b b' else S y b b'

instance (S : Bundle.Relation m) [∀ y b b', Decidable (S y b b')]
    (y : Fin m) (b b' : I) : Decidable (view s S y b b') := by
  unfold view
  split <;> infer_instance

theorem compatible {R : Bundle.Relation n} {S : Bundle.Relation m}
    (h : Bay.valid (dual c) s) (same : Bundle.Compatible c R S)
    (refl : ∀ y b, S y b b) :
    Bundle.Compatible (game c s) R (view s S) := by
  intro x y a a' b b' ha hb
  unfold view at hb
  split at hb
  · change (play (dual c) s).check y x b' a' = (play (dual c) s).check y x b a
    rw [Bay.same _ _ h y x b b' a' hb]
    simp only [play,dual,same _ _ _ _ _ _ ha (refl y b)]
  · rename_i k
    have e : s y = none := by simpa using k
    simpa only [game,play,dual,e] using same x y a a' b b' ha hb

theorem swap (P : Obs d) (Q : Obs k) (a b : I) :
    size (Q.P b * Tᴴ * P.P a) = size (P.P a * T * Q.P b) := by
  rw [size,size,← rectHSNorm_conjTranspose 1 (P.P a*T*Q.P b),
    conjTranspose_mul,conjTranspose_mul,P.ok.adj,Q.ok.adj,Matrix.mul_assoc]

def face (u : Weft.Trial (game c s) T ε) :
    Weft.Trial (play (dual c) s) Tᴴ ε where
  P := u.Q
  Q := u.P
  pos := u.pos
  test y x h b a e := by
    rw [swap]
    exact u.test x y (selected.mp h) a b e

def back (u : Weft.Trial (dual c) T ε) : Weft.Trial c Tᴴ ε where
  P := u.Q
  Q := u.P
  pos := u.pos
  test x y h a b e := by
    rw [swap]
    exact u.test y x (selected.mpr h) b a e

open Crown in
theorem forces {b : ℕ} (h : valid (dual c) s) (f : Point.Forces c b) :
    Point.Forces (game c s) (b+7) := by
  intro d k r T ε u ht he
  have g : Point.Forces (dual c) b := by
    intro d' k' r' Y η v hy t
    exact f (back v) (by rwa [size,rectHSNorm_conjTranspose]) t
  exact Bay.forces h g (face u) (by rwa [size,rectHSNorm_conjTranspose]) he

#print axioms good
#print axioms compatible
#print axioms forces
end
end MIPStar.Connes.Phase3Gap.Skiff
