import Connes.GapFormal.PlaneQuotient

/-! costprofile.tex, eq:asym and costlines.tex, lem:planes. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable [Fintype F]

/-- Rows where the two polynomial families differ (eq:asym). -/
def exceptional (r s : F → F[X]) := univ.filter fun y => r y ≠ s y

/-- The number of differing rows is bounded by the degree of the canceled factor (eq:asym). -/
lemma except_le {G J : F[X][Y]} {r : F → F[X]} {k : F} (hk : k ≠ 0)
    (h : Agrees (G*C (C k)) (G*J) r) (g : G ≠ 0) :
    #(exceptional r (quotient J k)) ≤ dy G := by
  refine le_trans (card_le_card ?_) (killed_le g)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra e
  exact (mem_filter.mp hi).2 (good_row hk h e).symm

/-- Asymmetric locator with exact integer margins (eq:asym). -/
theorem asymmetric {r c : F → F[X]} (hr : Bounds d r) (hc : Bounds d c)
    (h : Margin (Fintype.card F) a b d) (e : #(bad r c) < (a+1)*(b+1)) :
    ∃ s t : F → F[X], Bounds d s ∧ Bounds d t ∧
      (∀ x y, (s y).eval x = (t x).eval y) ∧
      #(exceptional r s) ≤ b ∧ #(exceptional c t) ≤ a := by
  have ha : a+d < Fintype.card F := by have k := h.short; omega
  obtain ⟨U,H,u,i,j,f,l,x,y⟩ := multiplied r c hr hc ha h.tall e
  obtain ⟨G,P,J,g,p,k,rfl,rfl⟩ := split U H u
  have w := width_le g p i f
  have v := height_le g p j l
  obtain ⟨wx,wy⟩ := two_axes g p k hr hc x y w v h
  obtain ⟨z,t,rfl⟩ := constant p (width_zero wx).1 (height_zero wy).1
  rw [map_mul,map_mul,swap_C_C] at y
  refine ⟨quotient J z,quotient (swap J) z,quotient_degree (width_zero wx).2 _,
    quotient_degree ((dx_swap _).le.trans (height_zero wy).2) _,compatible _ _,?_,?_⟩
  · exact (except_le t x g).trans (by omega)
  · exact (except_le t y (swapped g)).trans (show dx G ≤ a by omega)

#print axioms asymmetric
end MIPStar.GapFormal.ScalePrice.Plane
