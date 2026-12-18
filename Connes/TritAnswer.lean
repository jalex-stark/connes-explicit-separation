module

public import Connes.TritGame

@[expose] public section
/-! TRIT §2. Merge the unused fourth outcome into the null answer,
and collapse the last three answers into a single no. -/
namespace MIPStar.Connes.Trit

open Square Matrix

noncomputable section
variable {d k : ℕ}

def pick (U : M d) (p : K) : M d := if p = 0 then U else 1-U
def yes (P : Obs d) := P.P 0
def active (P : Obs d) := P.P 0 + P.P 1
def hidden (P : Obs d) := 1-active P
def face (P : Obs d) (a : J) := if a = 0 then P.P 0 else if a = 1 then P.P 1 else hidden P
def reply (P : Obs d) (b : K) := pick (yes P) b

theorem pick_sum (U : M d) : pick U 0 + pick U 1 = 1 := by
  change U+(1-U) = 1
  exact add_sub_cancel _ _

theorem pick_mul (U : M d) (h : IsStarProjection U) (p : K) :
    IsStarProjection (pick U p) := by
  fin_cases p
  · exact h
  · exact h.one_sub

variable (P : Obs d)

theorem yes_proj : IsStarProjection (yes P) := P.proj _

theorem active_proj : IsStarProjection (active P) := by
  constructor
  · change (P.P 0 + P.P 1) * (P.P 0 + P.P 1) = _
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,P.ok.idem,P.ok.idem,
      P.ok.orth 0 1 (by decide), P.ok.orth 1 0 (by decide),add_zero,zero_add]
    rfl
  · change (P.P 0 + P.P 1)ᴴ = _
    rw [conjTranspose_add,P.ok.adj,P.ok.adj]
    rfl

theorem face_proj (j : J) : IsStarProjection (face P j) := by
  fin_cases j
  · exact P.proj 0
  · exact P.proj 1
  · exact (active_proj P).one_sub

theorem face_sum : face P 0 + face P 1 + face P 2 = 1 :=
  pick_sum (active P)

theorem total : ∑ a, face P a = 1 := by
  rw [Fin.sum_univ_three,face_sum]

theorem active_face (i : K) : active P * face P (slot i) = face P (slot i) := by
  fin_cases i
  · change (P.P 0+P.P 1)*P.P 0 = P.P 0
    rw [Matrix.add_mul,P.ok.idem,P.ok.orth 1 0 (by decide),add_zero]
  · change (P.P 0+P.P 1)*P.P 1 = P.P 1
    rw [Matrix.add_mul,P.ok.idem,P.ok.orth 0 1 (by decide),zero_add]

theorem reject_first : (1-face P 0)*active P = face P 1 := by
  change (1-P.P 0)*(P.P 0+P.P 1) = P.P 1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,P.ok.idem,P.ok.orth 0 1 (by decide)]
  abel

theorem keep_first : face P 0*active P = face P 0 := by
  change P.P 0*(P.P 0+P.P 1) = P.P 0
  rw [Matrix.mul_add,P.ok.idem,P.ok.orth 0 1 (by decide),add_zero]

theorem face_out (i : K) : pick (face P 0) i * active P = face P (slot i) := by
  fin_cases i
  · exact keep_first P
  · exact reject_first P

theorem face_last : face P 2 = P.P 2 + P.P 3 := by
  have h := P.ok.total
  rw [Fin.sum_univ_four,add_assoc (P.P 0+P.P 1)] at h
  change 1 - (P.P 0 + P.P 1) = _
  rw [← h]
  abel

theorem reply_total : ∑ r, reply P r = 1 := by rw [Fin.sum_univ_two]; exact pick_sum _

theorem reply_last : reply P 1 = P.P 1 + P.P 2 + P.P 3 := by
  have h := P.ok.total
  rw [Fin.sum_univ_four] at h
  change 1 - P.P 0 = _
  rw [← h]
  abel

#print axioms face_out
#print axioms face_proj

end
end MIPStar.Connes.Trit
