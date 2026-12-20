import Connes.GapFormal.QuadProduct

/-! costpower.tex eq:quadratic. Local projections preserve both uniform marginal laws. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]


variable {O I C X : Type} [Fintype I] [Fintype C] [Fintype X] [Nonempty X]
  {p : Draw I} {z : O → I → C}

/-- Uniform local projections preserve pairwise independence (eq:quadratic). -/
theorem Letters.project [Nonempty C] (h : Letters p z) (f : O → C → X)
    (e : ∀ o u, (Draw.uniform C).E (fun y => u (f o y)) = (Draw.uniform X).E u) :
    Letters p (fun o i => f o (z o i)) := by
  constructor
  · intro a u
    exact (h.one a (fun x => u (f a x))).trans (e a u)
  · intro a b ne u
    rw [h.two _ _ ne (fun x y => u (f a x) (f b y))]
    simp_rw [e b (u _)]
    exact e a (fun x => (Draw.uniform X).E (u x))

/-- Restrict pairwise uniform letters along an injective index map (eq:quadratic). -/
theorem Letters.reindex {R : Type} [Nonempty C] (h : Letters p z)
    (f : R → O) (e : Function.Injective f) :
    Letters p (fun r => z (f r)) :=
  ⟨fun a => h.one (f a),fun _ _ ne => h.two _ _ (e.ne ne)⟩

variable [Fintype F] [AddCommGroup C]

/-- Output can truncate the constant term by an additive surjection. A further balanced recoding
allows arbitrary names for the letters (eq:quadratic). -/
structure Projection (F C X : Type) [Field F] [AddCommGroup C] [Fintype C]
    [Fintype X] [Nonempty X] where
  π : F →+ C
  onto : Function.Surjective π
  name : C → X
  law : ∀ f, (Draw.uniform C).E (fun c => f (name c)) = (Draw.uniform X).E f

/-- Adding a fixed shift before projecting preserves the uniform output (eq:quadratic). -/
lemma Projection.affine (d : Projection F C X) (c : C) {v : F} (hv : v ≠ 0) (f : X → ℝ) :
    (Draw.uniform F).E (fun t => f (d.name (c + d.π (v*t)))) = (Draw.uniform X).E f := by
  refine (uniform_equiv (Equiv.mulLeft₀ v hv) (fun t => f (d.name (c+d.π t)))).trans ?_
  rw [Lists.push d.π (map_add d.π) d.onto (fun a => f (d.name (c+a)))]
  exact (uniform_equiv (Equiv.addLeft c) (fun a => f (d.name a))).trans (d.law f)

#print axioms Letters.project
#print axioms Projection.affine
end MIPStar.GapFormal.Power
