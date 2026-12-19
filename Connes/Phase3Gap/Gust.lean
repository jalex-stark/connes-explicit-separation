import Connes.Phase3Gap.ReefRecover

/-! Relabel the selector before recovering a hidden column. The
second matching uses the opposite convention for its selector.
Only the auxiliary reconstruction is relabeled. -/
namespace MIPStar.Connes.Phase3Gap.Gust
open Square Matrix Weft Bay Win
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def rotate (b : I) : I := ![2,3,0,1] b
theorem twice : ∀ b, rotate (rotate b) = b := by decide

def change (h : Bool) : Equiv.Perm I :=
  if h then ⟨rotate,rotate,twice,twice⟩ else Equiv.refl I

theorem twice' (h : Bool) (b : I) : change h (change h b) = b := by
  cases h
  · rfl
  · exact twice b

def retag (c : Play n m) (w : Fin m → Bool) : Play n m where
  choices := c.choices
  check x y a b := c.check x y a (change (w y) b)

def same (w : Fin m → Bool) (s : Code m n) : Prop :=
  ∀ y, match s y with
  | none => True
  | some z => (∀ b, sign (change (w y) b) z.fst = sign b z.fst) ∧
      (∀ b b', report s y b b' → report s y (change (w y) b) (change (w y) b'))

instance (w : Fin m → Bool) (s : Code m n) : Decidable (same w s) := by
  unfold same
  letI (y : Fin m) : Decidable (match s y with
      | none => True
      | some z => (∀ b, sign (change (w y) b) z.fst = sign b z.fst) ∧
        (∀ b b', report s y b b' → report s y (change (w y) b) (change (w y) b'))) := by
    cases s y <;> dsimp <;> infer_instance
  infer_instance

variable {c : Play n m} {s : Code m n} {w : Fin m → Bool}

theorem sync (h : same w s) (x : Fin n) (y : Fin m) (a b : I) :
    (Skiff.game (retag c w) s).check x y a b =
    (Skiff.game c s).check x y a (change (w y) b) := by
  have p := h y
  cases e : s y with
  | none => simp only [Skiff.game,play,retag,Skiff.dual,e]
  | some z =>
    rw [e] at p
    simp only [Skiff.game,play,retag,Skiff.dual,e,p.1]

theorem compatible {R : Bundle.Relation n} {S : Bundle.Relation m}
    (h : valid (Skiff.dual (retag c w)) s) (q : same w s)
    (g : Bundle.Compatible c R S) (r : ∀ y b, S y b b) :
    Bundle.Compatible (Skiff.game c s) R (Skiff.view s S) := by
  intro x y a a' b b' i j
  unfold Skiff.view at j
  cases e : s y with
  | none =>
    simp only [e,Option.isSome_none,Bool.false_eq_true,if_false] at j
    simpa only [Skiff.game,play,Skiff.dual,e] using g x y a a' b b' i j
  | some z =>
    have p := q y
    rw [e] at p
    simp only [e,Option.isSome_some,if_true] at j
    have eq : Bundle.Compatible (retag c w) R (fun _ u v => u = v) := by
      rintro l v u u' a _ f rfl
      exact g l v u u' _ _ f (r v _)
    have res := Skiff.compatible h eq (fun _ _ => rfl) x y a a'
      (change (w y) b) (change (w y) b') i
      (by simpa only [Skiff.view,e,Option.isSome_some,if_true] using p.2 b b' j)
    simpa only [sync q,twice'] using res

noncomputable section
def perm (h : Bool) (q : Obs d) : Obs d where
  P i := q.P (change h i)
  ok :=
    ⟨fun i => q.ok.adj (change h i), fun i => q.ok.idem (change h i),
      fun i j e => q.ok.orth (change h i) (change h j) ((change h).injective.ne e),
      (Equiv.sum_comp (change h) q.P).trans q.ok.total⟩

def pack (g : same w s) (u : Weft.Trial (Skiff.game c s) T ε) :
    Weft.Trial (Skiff.game (retag c w) s) T ε where
  P := u.P
  Q y := perm (w y) (u.Q y)
  pos := u.pos
  test x y h a b e := by
    rw [sync g] at e
    exact u.test x y h a _ e

open Reef

def restore (w : Fin m → Bool) (u : Weft.Trial (mute (retag c w) s) T ε) :
    Weft.Trial (mute c s) T ε where
  P := u.P
  Q y := perm (w y) (u.Q y)
  pos := u.pos
  test x y h a b e := by
    exact u.test x y h a (change (w y) b) (by simpa only [mute,retag,twice'] using e)

theorem repair (g : same w s) (h : valid (Skiff.dual (retag c w)) s)
    (u : Weft.Trial (Skiff.game c s) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧
      ∃ v : Weft.Trial (mute c s) Y (3*ε/2), Charge c v.P v.Q Y (3*ε/2) := by
  obtain ⟨D,K,Y,e,v,q⟩ := Reef.repair h (pack g u) ht
  refine ⟨D,K,Y,e,restore w v,?_⟩
  intro x y t
  apply le_trans _ (q x y t)
  apply le_of_eq
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (change (w y)) _)
  simp only [retag,twice',restore,perm]

#print axioms sync
#print axioms compatible
#print axioms repair
end
end MIPStar.Connes.Phase3Gap.Gust
