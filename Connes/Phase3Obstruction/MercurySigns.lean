import Connes.Phase3Obstruction.MercuryMoment

/-!
Use Prepared for the full tuple in WordPush.Smooth, SignWalk.Correct,
and TwinSigns. Keep the original push on the five lamps.
-/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open Crown AltPort Matrix ConnesALT ConnesRound
open Terminal (Regular Profile)
open WordPush (Inputs word smooth push)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {X Y : CMatrix d} {β δ r : ℝ}
variable {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p₀ p : Profile} {A B : StarSubalgebra ℂ (CMatrix d)}

theorem word_bound (g : Prepared G β) (hp : Direct.Admissible p) (v : Regular p G B)
    (hx : X ∈ B) (hn : matrixOpNorm X ≤ 1) (w : List (Fin 9)) :
    disp (word G w) X ≤ 100*p.energy + (2+6*w.length)*β := by
  obtain ⟨Y,_,hd,h⟩ := g X hn _ hp.propagate (v.energy X hx hn)
  have hh := WordPush.word_disp h w
  linarith only [disp_change (word G w) X Y,hh,hd]

theorem correct [NeZero d] (g : Prepared G β) (hp : Direct.Admissible p) (t : Inputs H G β)
    (b : Terminal.Regular p G B) (w : List (Fin 9)) :
    ∃ v : UnitaryMatrix d, (∀ Z ∈ B, v.val * Z = Z * v.val) ∧
      Crown.Near (100*p.energy + (2+6*w.length)*β) (word G w) v := by
  have := hp.energy
  have := t.nonneg
  obtain ⟨v,hv,he⟩ := SignWalk.polar B (word G w)
    (r:=(100*p.energy + (2+6*w.length)*β)^2) (by
      intro x hx
      rw [Crown.sq_comm]
      exact pow_le_pow_left₀ (disp_pos _ _)
        (word_bound g hp b hx.1 (matrixOpNorm_unitary_le ⟨_,hx.2⟩) w) _)
  exact ⟨v,hv,Crown.Near.of_sq (by positivity) he⟩

open SignWalk (product sandwich)
theorem rotate (g : Prepared G β) (hp : Direct.Admissible p₀) (fp : Direct.Admissible p) (t : Inputs H G β)
    (a : Regular p₀ H A) (b : Regular p G B) (u : UnitaryMatrix d) (hu : u.val ∈ B)
    (hy : matrixOpNorm Y ≤ 1) (hh : ∀ i, disp (H i) Y ≤ r) :
    ∃ Z ∈ A, matrixOpNorm Z ≤ 1 ∧ hsNorm (act u Y - Z) ≤
      p₀.price*(r+12*β) + (100*p.energy + 2*β) + p₀.distance := by
  have hn := matrixOpNorm_unitary_le u
  obtain ⟨V,hv,hd,he⟩ := g u.val hn _ fp.propagate (b.energy _ hu hn)
  have hv' : matrixOpNorm (star V) ≤ 1 := by rwa [matrixOpNorm_star]
  have h1 : matrixOpNorm (V*Y) ≤ 1 := Block.hmul hv hy
  have h2 : ∀ i, disp (H i) (V*Y*star V) ≤ r + 12*β := by
    intro i
    obtain ⟨j,hj⟩ := t.sub i
    have ej : disp (H i) V ≤ 6*β := hj ▸ he j
    have et : disp (H i) (star V) = disp (H i) V := by
      rw [disp_eq,disp_eq,hsNorm_unitary_commutator_star]
    linarith only [product (H i) h1 hv',product (H i) hv hy,ej,et,hh i]
  obtain ⟨Z,hz,nz,ez⟩ := Direct.to_alg hp a (Block.hmul h1 hv') h2
  exact ⟨Z,hz,nz,(triangle _ (V*Y*star V) _).trans
    (by linarith only [ez,SignWalk.sandwich u hy hv,hd,b.energy u.val hu hn])⟩

theorem signed (g : Prepared G β) (hp : Direct.Admissible p₀) (fp : Direct.Admissible p) (t : Inputs H G β)
    (a : Regular p₀ H A) (b : Regular p G B) (w : List (Fin 9))
    {v : UnitaryMatrix d} (hv : Near δ (word G w) v)
    (hr : 2*δ + (256*p₀.energy + (1+10369*w.length)*β) +
      (p₀.price*(5*β+12*β) + (100*p.energy+2*β) + p₀.distance) ≤ r) :
    Direct.Signed A B v r := by
  intro u hu x hx
  have xn := matrixOpNorm_unitary_le x
  obtain ⟨Y,hy,hd,hh⟩ := push t.lamps t.press xn w
  obtain ⟨Z,hz,_,he⟩ := rotate g hp fp t a b u hu hy hh
  change ∃ z ∈ A, q (act u (act v x.val) - z) ≤ _
  have h := triangle (act u (act v x.val)) (act u Y) Z
  rw [←map_sub,act_norm] at h
  have h' := triangle (act v x.val) (act (word G w) x.val) Y
  exact ⟨Z,hz,(hs_le_iff.mp (h.trans (by
    linarith only [h',hv.symm.action xn,hd,he,a.energy x.val hx xn,hr]))).1⟩

#print axioms signed

end
end MIPStar.Connes.Phase3Obstruction.Mercury
