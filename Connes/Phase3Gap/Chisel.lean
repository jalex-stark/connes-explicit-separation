import Connes.Phase3Gap.ChiselBasic

/-! One list of eighteen estimates, with a different price cap for
the whole list, the shears, and the seven lamp relations. -/
namespace MIPStar.Connes.Phase3Gap.Chisel
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest Point Phase3Obstruction
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {d k : ℕ} {B : Base d} {D : CMatrix d} {Z : Rect d k} {η ε δ β : ℝ}

structure Claims (q : Fin 18 → ℕ) (B : Base d) (R : ℕ → U d → U d → Prop) : Prop where
  order : R (q 0) (B.a^19) 1
  cycle : R (q 1) (B.r^3) 1
  ra : R (q 2) (ck B.r B.a) 1
  rb : R (q 3) (ck B.r B.b) 1
  cd : R (q 4) (ck B.c B.d1) 1
  za : R (q 5) (ck B.z B.a) 1
  zr : R (q 6) (ck B.z B.r) 1
  na : R (q 7) (ck (ck B.a B.b) B.a) 1
  nb : R (q 8) (ck (ck B.a B.b) B.b) 1
  tp : R (q 9) (ck B.t B.p) 1
  up : R (q 10) (ck B.u B.p) 1
  qp : R (q 11) (ck B.q B.p) B.u
  ta : R (q 12) (ck B.t B.a) 1
  tb : R (q 13) (ck B.t B.b) 1
  tc : R (q 14) (ck B.t B.c) 1
  te : R (q 15) (ck B.t B.e) 1
  move : R (q 16) (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))
  bad : R (q 17) (ck B.g B.l) (-1)

variable {q : Fin 18 → ℕ} {J K W : ℕ}

theorem Claims.pay {R S : ℕ → U d → U d → Prop} (s : Claims q B R)
    (f : ∀ {j a b}, R j a b → S j a b) : Claims q B S :=
  ⟨f s.order,
   f s.cycle,
   f s.ra,
   f s.rb,
   f s.cd,
   f s.za,
   f s.zr,
   f s.na,
   f s.nb,
   f s.tp,
   f s.up,
   f s.qp,
   f s.ta,
   f s.tb,
   f s.tc,
   f s.te,
   f s.move,
   f s.bad⟩

def weightLimits : Fin 18 → ℕ := ![294,6,6,40,140,36,12288,168,168,1400,1400,2500,12288,12288,12288,12288,12288,12288]

def prices (q : Fin 18 → ℕ) (δ : ℝ) : Atlas.Prices :=
  ⟨(q 0 : ℝ)*δ,
   (q 5 : ℝ)*δ,
   (q 2 : ℝ)*δ,
   (q 3 : ℝ)*δ,
   (q 7 : ℝ)*δ,
   (q 8 : ℝ)*δ,
   (q 4 : ℝ)*δ⟩

def Rate (D : CMatrix d) (δ : ℝ) (i : ℕ) := WeightedNear D ((i:ℝ)*δ)

theorem enlarge {a b : U d} {i j : ℕ} (p : 0 ≤ δ) (u : i ≤ j*J)
    (v : Rate D δ i a b) : WeightedNear D ((j:ℝ)*(J*δ)) a b := by
  apply WeightedNear.mono v
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) p

theorem broad (p : 0 ≤ δ) (f : Claims q B (Rate D δ))
    (g : ∀ i, q i ≤ weightLimits i*J) :
    Terms B (fun j => WeightedNear D ((j:ℝ)*(J*δ))) :=
  ⟨enlarge p (g 0) f.order,
   enlarge p (g 1) f.cycle,
   enlarge p (g 2) f.ra,
   enlarge p (g 3) f.rb,
   enlarge p (g 4) f.cd,
   enlarge p (g 5) f.za,
   enlarge p (g 6) f.zr,
   enlarge p (g 7) f.na,
   enlarge p (g 8) f.nb,
   enlarge p (g 9) f.tp,
   enlarge p (g 10) f.up,
   enlarge p (g 11) f.qp,
   enlarge p (g 12) f.ta,
   enlarge p (g 13) f.tb,
   enlarge p (g 14) f.tc,
   enlarge p (g 15) f.te,
   enlarge p (g 16) f.move,
   enlarge p (g 17) f.bad⟩

theorem narrow (p : 0 ≤ δ) (f : Claims q B (Rate D δ))
    (g : ∀ i : Fin 4, q (![1,9,10,11] i) ≤ weightLimits (![1,9,10,11] i)*K) :
    Pilot.Swing B (fun j => WeightedNear D ((j:ℝ)*(K*δ))) :=
  ⟨enlarge p (g 0) f.cycle,
   enlarge p (g 1) f.tp,
   enlarge p (g 2) f.up,
   enlarge p (g 3) f.qp⟩

theorem uniform (p : 0 ≤ δ) (f : Claims q B (Rate D δ))
    (g : ∀ i, q i ≤ W) : Terms B (fun _ => WeightedNear D (W*δ)) := by
  have pay {a b : U d} {i : ℕ} (u : i ≤ W) (v : Rate D δ i a b) :
      WeightedNear D (W*δ) a b :=
    WeightedNear.mono v (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) p)
  exact
    ⟨pay (g 0) f.order,
     pay (g 1) f.cycle,
     pay (g 2) f.ra,
     pay (g 3) f.rb,
     pay (g 4) f.cd,
     pay (g 5) f.za,
     pay (g 6) f.zr,
     pay (g 7) f.na,
     pay (g 8) f.nb,
     pay (g 9) f.tp,
     pay (g 10) f.up,
     pay (g 11) f.qp,
     pay (g 12) f.ta,
     pay (g 13) f.tb,
     pay (g 14) f.tc,
     pay (g 15) f.te,
     pay (g 16) f.move,
     pay (g 17) f.bad⟩

theorem fine (f : Claims q B (Rate D δ)) : Atlas.Fine B D (prices q δ) :=
  ⟨f.order,
   f.za,
   f.ra,
   f.rb,
   f.na,
   f.nb,
   f.cd⟩

#print axioms broad
#print axioms narrow
#print axioms uniform
#print axioms fine
end
end MIPStar.Connes.Phase3Gap.Chisel
