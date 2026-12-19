import Connes.Twine.Cut
import Connes.Phase3Wing.Seed
import Connes.Phase3Wing.Sector

/-! A fixed arithmetic charge per type of directional operation. -/
namespace MIPStar.Connes.Phase3Wing.Balance.Micro
open Square Matrix AltPort Trit Clip Cross Scene
noncomputable section
variable {d k w n l t : ℕ} {δ : ℝ} {T : Rect d k}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w} {i j m : J} {x : I} {F : Scene g}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def Paid (F : Scene g) (p : Pin w) (i : J) (x : I) (n : ℕ) :=
  F.Direction p x (adj x i) (n*δ)

theorem raise (h : Paid F p i x n) (e : n ≤ t) : Paid F p i x t :=
  Scene.Direction.mono h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) g.nonneg)

theorem begin_at (h : F.Keeps p i)
    (t : Slide T (35936*δ) (g.u (F.addr j,0)) (g.u p) true)
    (e : i ≠ j) (x : I) : Paid F p i x 64864 := by
  have u := h.local_eigen x
  rw [← F.still x] at u
  have v : Cross.Fixed (L (g.u p) (F.corner x)) (35936*δ+9216*δ) (F.axis (adj x i) j) := by
    have z := F.on_corner x ((F.orientation x j (g.u p)).mpr t)
    rw [AtVec,L_mul,L_neg,L_mul] at z
    have w := z.trans (Square.Close.L (F.eigen x j) (g.u p)).neg
    rw [turn _ _ e,Cross.Fixed,L_neg]
    simpa only [neg_neg] using w.neg
  exact (from_two e u v).mono (by push_cast; linarith only)

theorem side (h : Paid F p i x n) (c : g.Branch (F.atPin x i) p q) :
    Paid F q i x (n+20480) :=
  (Scene.Direction.side h c).mono (by push_cast; linarith only)

theorem full (h : Paid F p i x n) (e : apart i j m) (v : F.Keeps q j)
    (z : F.Keeps r m) (c : AtVec T (8192*δ) (g.u r * g.u p) (g.u q)) :
    Paid F q j x (n+47104) :=
  (Scene.Direction.full h e v z c).mono (by push_cast; linarith only)

def toll (i : J) (l n : ℕ) := (if i=2 then 2*l else l) + n + 40000

theorem gate_at (h : Paid F p i x l) (t : Paid F q j (adj x i) n) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    {z : ℕ} (r : toll i l n = z) : Paid F q j x z := by
  subst z
  exact (Twine.ride h t e u v c).mono (by unfold toll Twine.fee; split <;> push_cast <;> ring_nf <;> exact le_rfl)

theorem part_at (h : Paid F p i x l) (t : Paid F q j x n)
    (e : apart i j m) (v : F.Keeps q j) (z : F.Keeps r m)
    (c : g.Branch p q r) {o : ℕ} (a : 2*l+n+56320 = o) :
    Paid F r m x o := by
  subst o
  have nd := g.nonneg
  unfold Paid at h t ⊢
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have hz := z.local_eigen x
  have hw := (h m).through (F.after x p (z.all (adj x i)))
  rw [turn _ _ e.2.2] at hw
  have c' := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  have hg := F.after x p (c'.right (g.mirrored q))
  rw [AtVec,L_mul _ (g.u q),L_mul _ (g.u q)] at hg
  have hb := F.restrict_branch x c
  rw [add_L,add_L] at hb
  have u := Twine.fourth hb hx hy hz hw hg
  rw [← turn _ _ (Ne.symm e.2.1)] at u
  rw [← still _ x] at hz
  exact (from_two e.2.1 u hz).mono (by push_cast; linarith only [nd])

theorem collect (e : i ≠ j) (a : Paid F p i 0 n) (b : Paid F p i 1 n)
    (c : Paid F p i 2 n) (d : Paid F p i 3 n) :
    Slide T (2*(n*δ+9216*δ)) (g.u (F.addr j,0)) (g.u p) true := by
  have h : ∀ x, F.Direction p x (adj x i) (n*δ) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  apply combine F
  intro x
  apply (F.orientation x j (g.u p)).mp
  rw [AtVec,L_mul,L_neg,L_mul]
  have k := h x j
  rw [Scene.turn _ _ e] at k
  exact k.of_negative.trans ((Square.Close.L (F.eigen x j) (g.u p)).neg.symm)

#print axioms part_at
#print axioms collect
end
end MIPStar.Connes.Phase3Wing.Balance.Micro
