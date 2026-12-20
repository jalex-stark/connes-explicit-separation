import Connes.GapFormal.PlaneNull

/-! costprofile.tex. Compressed records for the bidegree dimension inequality. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

variable [Fintype F] {r : F → F[X]}

/-- Compressed data with extra coefficients only for rows killed by the common factor
(prop:collision). -/
abbrev Record (G : F[X][Y]) (n d : ℕ) :=
  (F → Fin (n+d) → F) × (↥(killed G) → Fin n → F)

/-- Record the projected combinations and the required extra coefficients (prop:collision). -/
def record (G : F[X][Y]) (r : F → F[X]) (n d : ℕ) (U V : F[X][Y]) :
    Record G n d :=
  (fun y => cut (n+d) (project r U V y),fun y => cut n (row V y.val))

/-- Equal compressed records force a vanishing row of the difference combination
(prop:collision). -/
lemma same_record (k : Agrees (G*P) (G*J) r) (hr : Bounds d r) {U V A B : F[X][Y]}
    (u : dx U < n+d) (v : dx V < n) (a : dx A < n+d) (b : dx B < n)
    (e : record G r n d U V = record G r n d A B) (y : F) :
    row ((U-A)*P + (V-B)*J) y = 0 := by
  apply project_null k
  · exact project_diff (cut_inj (project_deg hr u v y) (project_deg hr a b y)
      (congrFun (congrArg Prod.fst e) y))
  · intro s
    rw [row_sub,sub_eq_zero]
    exact cut_inj ((row_degree _ _).trans_lt v) ((row_degree _ _).trans_lt b)
      (congrFun (congrArg Prod.snd e) ⟨y,mem_filter.mpr ⟨mem_univ _,s⟩⟩)

#print axioms same_record
end MIPStar.GapFormal.ScalePrice.Plane
