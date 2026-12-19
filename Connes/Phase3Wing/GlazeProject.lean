import Connes.Phase3Small.BeamDeliver

/-! A rejected event may consist of two disjoint coarse rectangles. Group
them before transferring the event through the second square. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix AltPort Mux Finset
open Nine (pull size_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ}
    (p : Meter Bool d) (q r : Meter Bool k)

def band (T : Rect d k) : Rect d k :=
  p.P true*T*q.P true + p.P false*T*r.P true

theorem band_sq (T : Rect d k) : size (band p q r T)^2 =
    size (p.P true*T*q.P true)^2 + size (p.P false*T*r.P true)^2 := by
  have ortho : (p.P true*T*q.P true)ᴴ * (p.P false*T*r.P true) = 0 := by
    rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.P true) (p.P false),p.ok.orth true false (by decide)]
    simp
  rw [band,← sub_neg_eq_add,size,rectHSNorm_sub_sq,
    matrixTraceReal_gram,matrixTraceReal_gram,Matrix.mul_neg,ortho]
  simp [size,matrixTraceReal]

theorem band_le (T : Rect d k) : size (band p q r T) ≤ size T := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [band_sq]
  have left (u : Bool) (B : Meter Bool k) : size (p.P u*T*B.P true)^2 ≤ size (p.P u*T)^2 := by
    have h := (Square.Close.rproj (X:=p.P u*T) (Y:=0) (a:=size (p.P u*T))
      (by simp [Square.Close]) (B.proj true))
    rw [Square.Close,Matrix.zero_mul,sub_zero] at h
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h 2
  apply (add_le_add (left true q) (left false r)).trans
  have e := mass p q T
  rw [Fintype.sum_bool] at e
  have f (u : Bool) : ∑ v, size (p.P u*T*q.P v)^2 = size (p.P u*T)^2 := by
    let one := p.post (fun _ => ())
    have ho : one.P () = 1 := by simpa only [Fintype.sum_unique] using one.ok.total
    simpa only [Fintype.sum_unique,ho,Matrix.one_mul] using mass one q (p.P u*T)
  rw [f,f] at e
  exact e.le

theorem shift {X Y : Rect d k} (h : Square.Close δ X Y) :
    Square.Close δ (band p q r X) (band p q r Y) := by
  rw [Square.Close,band,band,add_sub_add_comm,← Matrix.sub_mul,← Matrix.sub_mul,
    ← Matrix.mul_sub,← Matrix.mul_sub]
  exact (band_le p q r _).trans h

theorem move (T : Rect d k) (u : U d) (v : U k) :
    size (band (pull p u) (pull q v⁻¹) (pull r v⁻¹) T) =
      size (band p q r (u.val*T*v.val)) := by
  apply (sq_eq_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [band_sq,band_sq,size_pull,size_pull]

theorem scale (T : Rect d k) (z : ℂ) :
    band p q r (z • T) = z • band p q r T := by
  simp only [band,Matrix.mul_smul,Matrix.smul_mul,smul_add]

#print axioms shift
#print axioms move
end
end MIPStar.Connes.Phase3Wing.Glaze
