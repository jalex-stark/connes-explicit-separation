module

public import Connes.Prism.Disjoint
public import Connes.Prism.Polynomial

@[expose] public section
/-! A conditional reading consists of the two distinguishable slots of one
ternary measurement. Each slot can be mirrored on its own by compressing
against the primary outcome. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k : ℕ} {F G H J : M d} {A B : M k} {δ ε : ℝ} {T : Rect d k}

structure Port (T : Rect d k) (B : M k) (F G : M d) (δ : ℝ) : Prop where
  pos : IsStarProjection F
  neg : IsStarProjection G
  on : size (F*T*(1-B)) ≤ δ
  off : size (G*T*B) ≤ δ
  first : ∃ P : M k, IsStarProjection P ∧ Square.Close (32*δ) (F*T) (T*P)
  last : ∃ P : M k, IsStarProjection P ∧ Square.Close (32*δ) (G*T) (T*P)

theorem Port.swap (h : Port T B F G δ) : Port T (1-B) G F δ :=
  ⟨h.neg,h.pos,by rw [sub_sub_cancel]; exact h.off,h.on,h.last,h.first⟩

def seen (X : Obs d) (c : K) := face X (slot c)

theorem seen_sum (X : Obs d) (c : K) : seen X c + seen X (opp c) = active X := by
  fin_cases c
  · rfl
  · exact add_comm (X.P 1) (X.P 0)

theorem seen_proj (X : Obs d) (c : K) : IsStarProjection (seen X c) :=
  face_proj X _

theorem seen_guard {X : Obs d} (h : Square.Close (3*δ) (active X*T) (T*A)) (c : K) :
    size (seen X c*T*(1-A)) ≤ 3*δ := by
  have t := (compl h).lproj (seen_proj X c)
  have eq : seen X c*(1-active X) = 0 := by
    have v := congrArg Matrix.conjTranspose (active_face X c)
    rw [conjTranspose_mul,(active_proj X).isSelfAdjoint.isHermitian.eq,
      (face_proj X _).isSelfAdjoint.isHermitian.eq] at v
    rw [Matrix.mul_sub,Matrix.mul_one]
    exact sub_eq_zero.mpr v.symm
  rw [← Matrix.mul_assoc,eq,Matrix.zero_mul,← Matrix.mul_assoc] at t
  exact Wire.of_zero t.symm

theorem port {X : Obs d} (h : Meet T X A B δ) (u : IsStarProjection A)
    (v : IsStarProjection B) : Port T B (seen X 0) (seen X 1) δ :=
  ⟨seen_proj X 0,seen_proj X 1,h.on,h.off,
    part (seen_proj X 0) u v (meet_slot h v) (seen_guard h.key 0),
    part (seen_proj X 1) u v.one_sub (meet_flip h v) (seen_guard h.key 1)⟩

theorem tested_port {X : Obs d} (c : K) (h : Meet T X A (pick B c) δ)
    (u : IsStarProjection A) (v : IsStarProjection B) :
    Port T B (seen X c) (seen X (opp c)) δ := by
  fin_cases c
  · exact port h u v
  · have z := (port h u v.one_sub).swap
    change Port T (1-(1-B)) (seen X 1) (seen X 0) δ at z
    rw [sub_sub_cancel] at z
    exact z

theorem cross (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B) : size (J*(F*T)) ≤ 448*δ := by
  obtain ⟨P,i,h⟩ := p.first
  obtain ⟨R,j,g⟩ := r.last
  have t : δ ≤ 32*δ := by linarith
  exact (disjoint p.pos r.neg i j b (by positivity) h g
    (p.on.trans t) (r.off.trans t)).trans (by linarith)

theorem together (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B) : size ((G+J)*((F+H)*T)) ≤ 1792*δ := by
  have a := (Wire.at_zero (cross p p n b)).add (Wire.at_zero (cross r p n b))
  have c := (Wire.at_zero (cross p r n b)).add (Wire.at_zero (cross r r n b))
  have z := a.add c
  rw [zero_add,zero_add] at z
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  exact (Wire.of_zero z).trans (by linarith)

theorem left_total (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B)
    (h : Square.Close ε (weight (F+G+(H+J))*T) T) :
    Square.Close (7168*δ+ε) ((weight (F+H)+weight (G+J))*T) T := by
  have i := together p r n b
  have j := together p.swap r.swap n b.one_sub
  have z := Cross.factor ((Wire.at_zero i).add (Wire.at_zero j))
  rw [zero_add,zero_add] at z
  refine Square.Close.trans ?_ h
  rw [Square.Close,← Matrix.sub_mul,show
      weight (F+H) + weight (G+J) - weight (F+G+(H+J)) =
      ((G+J)*(F+H)+(F+H)*(G+J))+((G+J)*(F+H)+(F+H)*(G+J)) by
    simp only [weight,add_mul,mul_add]
    abel]
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  exact (Wire.of_zero z).trans (by linarith)

theorem capture (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B) (z : Square.Close ε (weight (F+G+(H+J))*T) T) :
    Square.Close (7200*δ+ε) (weight (F+H)*T) (T*B) := by
  have u := p.on
  have v := r.on
  have u' := p.off
  have v' := r.off
  simp only [Matrix.mul_assoc] at u v u' v'
  have x := stripped u v p.pos r.pos
  have y := stripped u' v' p.neg r.neg
  rw [← Matrix.mul_assoc] at x y
  have e := (left_total p r n b z).rproj b
  have a := ((Wire.skip x).symm.add (Wire.at_zero y).symm)
  rw [add_zero,← Matrix.add_mul,← Matrix.add_mul] at a
  exact (a.trans e).mono (by linarith)

theorem activate (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B) (z : Square.Close ε (weight (F+G+(H+J))*T) T) :
    Copy T B (720*δ+ε/10) := by
  have h := weight_herm (p.pos.isSelfAdjoint.add r.pos.isSelfAdjoint).isHermitian
  have g := round_mirror h b (capture p r n b z)
  exact ⟨_,matrixHalfProjection_isStarProjection _,g.mono (by linarith)⟩

#print axioms activate
end
end MIPStar.Connes.Prism
