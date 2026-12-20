import Connes.GapFormal.RawStatistic
import Connes.GapFormal.ReadGeometry

/-! Dinur/paper/costdecode.tex eq:cutoff and costdirect.tex. Apply
one local decoder at each address. Endpoint postprocessing cannot
increase the prediction error. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Wire
variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

namespace Protocol
variable [Fintype X] [Fintype Y] [Nonempty X] (e : Protocol X Y F)
variable {I J : Type} [Fintype I] [Fintype J]
  (d : Decoder.Addresses X Y L L I J Weight F)

variable {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  (S : Exposure ((e.sampler d).menu.game e.verify q hq) f.price ι κ)
  (i : Site X Y) (u : ι × κ → ℂ)

variable (b : e.Book d) (M : Site X Y → POVM L ι) (N : Site X Y → POVM L κ)

/-- The terminal postprocessing cannot increase the raw prediction error (eq:cutoff). -/
theorem predict_le (z : Pair X Y) :
    (e.sampler d).predError S (e.claims d b) (e.pointTest d b) M N z u ≤
      e.geometry.rawL (e.fromL d S (front z)) (e.fromR d S (front z))
        (d.anchors.ok (front z)) b.reading (M (front z)) (N (front z)) u := by
  simp only [Sampler.predError,sampler,data,Draw.product_E,Draw.map_E,claims,pointTest,
    show ∀ w, e.point z w = (fun a => e.last z w.1 (e.scalar w.1 a.1)) from fun _ => rfl,
    show ∀ v, b.sums z v (Fin.last 18) = fun l => e.last z v (b.reading l v)
      from fun v => funext (b.last z v),Draw.const,Geometry.rawL]
  refine Draw.mono _ fun v => Draw.mono _ fun w => div_le_div_of_nonneg_right
    (add_le_add ?_ ?_) (by norm_num)
  · exact Geometry.postR (d.anchors.ok (front z)) (fun l => b.reading l v)
      (e.scalar v) Prod.fst (N (front z)) (S.P (line (front z) w)) u (e.last z v)
  · exact Geometry.postL (d.anchors.ok (front z)) (fun l => b.reading l v)
      (e.scalar v) Prod.fst (M (front z)) (S.Q (line (front z) w)) u (e.last z v)

/-- Use the local failure and cutoff inequalities at each address (eq:cutoff). -/
theorem use_bounds (h : ∀ i, e.geometry.Bound (e.fromL d S i) (e.fromR d S i)
    (d.anchors.ok i) b.reading (M i) (N i)) :
    (e.sampler d).Recovery S (e.claims d b) (e.pointTest d b) M N := by
  constructor
  · intro i v
    exact ((h i).loss v).trans (add_le_add
      (mul_le_mul_of_nonneg_left (e.point_le d S i v) W.mixWeights.1.le)
      (mul_le_mul_of_nonneg_left (e.batch_le d S i v) W.mixWeights.2.1.le))
  · intro z v
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (e.predict_le d S v b M N z))
      (sub_nonneg.mpr W.cutoff_range.2.le)).trans (((h (front z)).cutoff v).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (e.point_le d S (front z) v))
          (by unfold W.lineCut; positivity)) _))

/-- Choose a fixed pair of recovery POVMs at every address (eq:cutoff). -/
theorem recovers (h : ∀ i, e.geometry.Decodes (d.anchors.ok i) b.reading) :
    (e.sampler d).Recovers (e.claims d b) (e.pointTest d b) := by
  intro ι κ _ _ _ _ t f q hq E
  choose M N he using fun i => h i ι κ (e.fromL d E i) (e.fromR d E i)
  exact ⟨M,N,e.use_bounds d E b M N he⟩

end Protocol
end Wire
#print axioms Wire.Protocol.predict_le
#print axioms Wire.Protocol.use_bounds
#print axioms Wire.Protocol.recovers
end MIPStar.GapFormal.ScalePrice
