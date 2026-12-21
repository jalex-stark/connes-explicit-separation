import Connes.Phase3Small.Rules

/-! Every pair of coarse reports forcing a rejection
has a small joint amplitude. Use this first on the outer questions. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Finset Crown
open Double (Readout Test Reply Lift)
open Frame (played total check)
open Mux (coarse_sq)
open Nine (twice)
open Mux (Meter)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {c : Test} {w : Frame}

structure Raw (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : J → Meter Reply d
  q : J → Meter Reply k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (f : Reply → A) (g : Reply → B) (u : A) (v : B),
    (∀ a b, f a = u → g b = v → check w c x j a b = false) →
    size (((p x).post f).P u*T*((q j).post g).P v) ≤ δ

variable {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
    {corr : Corr J J (Fin l) (Fin t)}

namespace Raw
variable {δ : ℝ} (s : Raw w c T δ)

def magic : Magic T (32*δ) where
  p x := (s.p x).obs Prod.fst
  q j := (s.q j).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  test x j a b h := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply s.hit x j Prod.fst Prod.fst a b
    intro u v t w
    simp [check,Duo.edge,t,w,h]

#print axioms magic
end Raw
end
end MIPStar.Connes.Phase3Small

/-! The first lift transports any pair of inner events.
The inner tests at this stage apply only along outer edges. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Reply Letter Lift)
open Frame (check test)
open Duo (Site edge)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

structure Middle (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : Site → Meter Letter d
  q : Site → Meter Letter k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Site), edge u v → ∀ (f : Letter → A) (g : Letter → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → test w c u v i j = false) →
    size (((p u).post f).P a*T*((q v).post g).P b) ≤ δ

namespace Raw
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Raw w c T δ) (r : Lift s.magic)

theorem preimage (x j : J) (a b : I)
    (f : Letter → A) (g : Letter → B) (u : A) (v : B)
    (z : ∀ i l, f i = u → g l = v → test w c (x,a) (j,b) i l = false) :
    size (((s.p x).post (f ∘ Prod.snd)).P u *
      ((s.magic.p x).P a * T * (s.magic.q j).P b) *
      ((s.q j).post (g ∘ Prod.snd)).P v) ≤ δ := by
  change size (_ * (((s.p x).post Prod.fst).P a*T*((s.q j).post Prod.fst).P b) * _) ≤ _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((s.q j).post _).P v),
    Nine.both,Nine.both]
  apply s.hit
  rintro ⟨i,y⟩ ⟨l,z'⟩ k h
  simp only [Prod.mk.injEq,Function.comp_apply] at k h
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := h
  simp only [check,z _ _ ky hz,Bool.and_false]

end Raw
end
end MIPStar.Connes.Phase3Small
