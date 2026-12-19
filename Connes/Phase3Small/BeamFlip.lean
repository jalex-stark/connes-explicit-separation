import Connes.Phase3Small.GrainLinks

/-! Relabel the first square so that physical row zero, answer two
is the seed of the first extraction. All three Bob centers are
incident to this seed. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Finset AltPort
open Win (sign colsign)
open Duo (Site edge)
open Sector (A B C Peak)
open Double (Test bitA bitB)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε δ : ℝ}

def rename (p : Obs d) (f : Equiv.Perm I) : Obs d where
  P a := p.P (f.symm a)
  ok := ⟨fun _ => p.ok.adj _,fun _ => p.ok.idem _,
    fun _ _ h => p.ok.orth _ _ (f.symm.injective.ne h),
    (Equiv.sum_comp f.symm p.P).trans p.ok.total⟩

theorem ren_pick (p : Obs d) (f : Equiv.Perm I) (u : Bits) :
    (rename p f).pick u = p.pick (fun a => u (f a)) := by
  change (∑ a, Square.bit (u a) • p.P (f.symm a)) = _
  rw [← Equiv.sum_comp f (fun a => Square.bit (u a) • p.P (f.symm a))]
  simp only [Equiv.symm_apply_apply]
  rfl

def key (i : J) : Equiv.Perm I :=
  if i=1 then Equiv.refl I else (Equiv.swap 0 2).trans (Equiv.swap 1 3)

def phase (i j : J) (b : Bool) := if i=1 ∨ j=1 then b else !b

def flip (u : Site) : Site := (u.1,key u.1 u.2)

theorem near : ∀ u v, edge u v → edge (flip u) (flip v) := by decide +kernel

theorem key_a (p : Obs d) (i j : J) (b : Bool) :
    (rename p (key i)).pick (fun a => decide (sign a j = b)) =
      p.pick (fun a => decide (sign a j = phase i j b)) := by
  rw [ren_pick]
  exact congrArg p.pick (funext ((by decide : ∀ i j b a,
    decide (sign (key i a) j = b) = decide (sign a j = phase i j b)) i j b))

theorem key_b (p : Obs d) (i j : J) (b : Bool) :
    (rename p (key j)).pick (fun a => decide (colsign a j i = b)) =
      p.pick (fun a => decide (colsign a j i = phase i j b)) := by
  rw [ren_pick]
  exact congrArg p.pick (funext ((by decide : ∀ i j b a,
    decide (colsign (key j a) j i = b) = decide (colsign a j i = phase i j b)) i j b))

def square (g : Snap T ε) : Snap T ε where
  p i := rename (g.p i) (key i)
  q j := rename (g.q j) (key j)
  pos := g.pos
  link i j b := by rw [key_a,key_b]; exact g.link _ _ _

theorem cell (g : Snap T ε) (u v : Site) :
    ((square g).p (flip u).1).P (flip u).2 * T * ((square g).q (flip v).1).P (flip v).2 =
      (g.p u.1).P u.2 * T * (g.q v.1).P v.2 := by
  simp only [square,rename,flip,Equiv.symm_apply_apply]

variable {w : Frame} {c : Test} (s : Packet w c T δ) (p : Peak s.rates)

def gauge : Gauge (square s.square) (A p) (B p) (C p) where
  ρ := s.rates
  a := (Sector.gauge s p).a
  b := (Sector.gauge s p).b
  c := (Sector.gauge s p).c
  mate i j := by
    apply from_pick
    rw [square,key_a,key_b,Square.Close,Packet.square,pick_obs,pick_obs,Sector.bit_size,
      Packet.rates,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_rfl
  shift := (Sector.gauge s p).shift
  keep j b := by rw [square,key_a,key_b]; exact (Sector.gauge s p).keep _ _
  fix := (Sector.gauge s p).fix

#print axioms gauge
#print axioms cell
end
end MIPStar.Connes.Phase3Small.Beam
