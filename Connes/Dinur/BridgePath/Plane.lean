import Connes.Dinur.BridgePath.Four

/-! Splitting the two-coordinate transpose map using two dual vectors.
All constructions are internal to the original binary mask space U. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath

variable {U : Type} [AddCommGroup U]

theorem Parity.zero {f : U → Bool} (h : Parity f) : f 0 = false := by
  simpa only [zero_add, Bool.xor_self] using h 0 0

/-- The action of the two binary columns on a two-bit coefficient. -/
def combine (x y : U) (q : Four) := (if q.1 then x else 0) + (if q.2 then y else 0)

theorem combine_plus (ht : ∀ v : U, v+v=0) (x y : U) (q r : Four) :
    combine x y (Four.plus q r) = combine x y q + combine x y r := by
  have aux (b c : Bool) (v : U) : (if b ^^ c then v else 0) =
      (if b then v else 0) + (if c then v else 0) := by
    cases b <;> cases c <;> simp [ht]
  simp only [combine, Four.plus, aux]
  exact add_add_add_comm _ _ _ _

namespace Twist
variable (H : Twist U)

theorem zero_left (v : U) : H.bit 0 v = false := (H.left v).zero
theorem zero_right (v : U) : H.bit v 0 = false := (H.right v).zero

theorem two (hinj : Function.Injective H.bit) (v : U) : v+v=0 := by
  apply hinj
  funext w
  exact (H.left w v v).trans ((Bool.xor_self _).trans (H.zero_left w).symm)

def proj (x y w : U) : Four := (H.bit x w, H.bit y w)

theorem proj_add (x y v w : U) :
    H.proj x y (v+w) = Four.plus (H.proj x y v) (H.proj x y w) :=
  Prod.ext (H.right x v w) (H.right y v w)

theorem bit_combine (x y : U) (q : Four) (w : U) :
    H.bit (combine x y q) w = Four.dot q (H.proj x y w) := by
  rcases q with ⟨a,b⟩
  have add (s t : U) : H.bit (s+t) w = (H.bit s w ^^ H.bit t w) := H.left w s t
  cases a <;> cases b <;> simp [combine, Four.dot, proj, add, zero_left]

theorem detects (hinj : Function.Injective H.bit) {x : U} (hx : x ≠ 0) :
    ∃ w, H.bit x w = true := by
  by_contra h
  apply hx
  apply hinj
  funext w
  rw [H.zero_left]
  exact Bool.eq_false_iff.mpr fun hw => h ⟨w,hw⟩

/-- Distinct nonzero binary columns have separate dual witnesses. -/
theorem separates (hinj : Function.Injective H.bit) {x y : U} (hx : x ≠ 0) (hxy : x ≠ y) :
    ∃ w, H.bit x w = true ∧ H.bit y w = false := by
  by_contra h
  have he (w : U) (hw : H.bit x w = true) : H.bit y w = true := by
    by_cases hh : H.bit y w = true
    · exact hh
    · exact (h ⟨w,hw,Bool.eq_false_iff.mpr hh⟩).elim
  obtain ⟨v,hv⟩ := H.detects hinj hx
  have hv' := he v hv
  apply hxy
  apply hinj
  funext w
  cases hw : H.bit x w
  · have hvw : H.bit x (v+w) = true := by rw [H.right x v w, hv, hw]; rfl
    have hh := he (v+w) hvw
    rw [H.right y v w, hv'] at hh
    cases h' : H.bit y w <;> simp [h'] at hh ⊢
  · exact (he w hw).symm

end Twist

structure Plane (H : Twist U) (x y : U) where
  p : U
  q : U
  first : H.proj x y p = Four.E
  second : H.proj x y q = Four.F
  two : ∀ v : U, v+v=0

namespace Plane
variable {H : Twist U} {x y : U}

theorem exists_of_independent (hinj : Function.Injective H.bit)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : Nonempty (Plane H x y) := by
  obtain ⟨p,hp,hp'⟩ := H.separates hinj hx hxy
  obtain ⟨q,hq,hq'⟩ := H.separates hinj hy hxy.symm
  exact ⟨⟨p,q,Prod.ext hp hp',Prod.ext hq' hq,H.two hinj⟩⟩

variable (C : Plane H x y)

theorem section_proj (b : Four) : H.proj x y (combine C.p C.q b) = b := by
  rcases b with ⟨s,t⟩
  cases s <;> cases t
  · simp [combine, Twist.proj, Twist.zero_right]
  · simpa [combine] using C.second
  · simpa [combine] using C.first
  · change H.proj x y (C.p + C.q) = _
    rw [H.proj_add, C.first, C.second]
    rfl

end Plane
#print axioms Plane.exists_of_independent
end MIPStar.Connes.Dinur.BridgePath
