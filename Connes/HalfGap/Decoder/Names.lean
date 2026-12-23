import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope190
import Connes.HalfGap.Lemmas.Slope410
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantD
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.TraceRates
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.RawStop
import Connes.HalfGap.Lemmas.WideCoarse

/-! The decoder of the 832,202-byte game is repeated in this folder in dimension 17 and degree 13.
Results that depend on the dimension or the degree are restated in the namespace `Dim17`,
together with some auxiliary lemmas. The declarations exported here are the earlier ones
under a second name. -/

namespace MIPStar.GapFormal.Dim17
export MIPStar.GapFormal.ScalePrice (
  FiniteOdds Slot Stack blend budget charge cutoff fraction law passed profile reserved
  score tariff value variance_pos weighted)
end MIPStar.GapFormal.Dim17

namespace MIPStar.GapFormal.Dim17.Active
export MIPStar.GapFormal.ScalePrice.Active (
  prob)
end MIPStar.GapFormal.Dim17.Active

namespace MIPStar.GapFormal.Dim17.Anchors
export MIPStar.GapFormal.ScalePrice.Anchors (
  mismatch sample score start symm twice)
end MIPStar.GapFormal.Dim17.Anchors

namespace MIPStar.GapFormal.Dim17.Bell
export MIPStar.GapFormal.ScalePrice.Bell (
  Prompt Stable along center full x z)
end MIPStar.GapFormal.Dim17.Bell

namespace MIPStar.GapFormal.Dim17.Bell.Prompt
export MIPStar.GapFormal.ScalePrice.Bell.Prompt (
  a b both fst joint)
end MIPStar.GapFormal.Dim17.Bell.Prompt

namespace MIPStar.GapFormal.Dim17.Channel
export MIPStar.GapFormal.ScalePrice.Channel (
  Joint Lawful Rj Rj_comm Rj_star absorb agree aligned aligned_cap aligned_star alpha_lt
  alpha_pos centered cross_j density err_form err_le err_pos errorOp expand_blend form_le
  form_sq givenAt hashed_mismatch key_law local_cost m_add m_bind m_cond m_cong m_const
  m_flip m_herm m_im m_ip m_jensen m_left m_map m_mono m_point m_product m_re m_right
  m_scale m_sub m_sum mass mean_sandwich mismatch mixed_trace one_block recover
  remove_tail reserve sand_nn self_nn slotView sq_contr sq_pos sum_commutes to_forms turn)
end MIPStar.GapFormal.Dim17.Channel

namespace MIPStar.GapFormal.Dim17.Channel.BatchView
export MIPStar.GapFormal.ScalePrice.Channel.BatchView (
  adjust)
end MIPStar.GapFormal.Dim17.Channel.BatchView

namespace MIPStar.GapFormal.Dim17.Channel.Components
export MIPStar.GapFormal.ScalePrice.Channel.Components (
  inner orth plus scalar square)
end MIPStar.GapFormal.Dim17.Channel.Components

namespace MIPStar.GapFormal.Dim17.Channel.Fee
export MIPStar.GapFormal.ScalePrice.Channel.Fee (
  A₀ K_pos K₀ at_zero c cap credit d d_pos den_pos edge edge_nn extra fixed g gap_nn h₁
  h₂ lam m m_lt m_pos prices qJ qP r rate s sc_pos scale shift test weight α β ε η ν)
end MIPStar.GapFormal.Dim17.Channel.Fee

namespace MIPStar.GapFormal.Dim17.Channel.Joint
export MIPStar.GapFormal.ScalePrice.Channel.Joint (
  G P W X Z bothprice capOp defect free initial lift lower saved shortfall start upper)
end MIPStar.GapFormal.Dim17.Channel.Joint

namespace MIPStar.GapFormal.Dim17.Circuit
export MIPStar.GapFormal.ScalePrice.Circuit (
  Legal View expand gate half high product single)
end MIPStar.GapFormal.Dim17.Circuit

namespace MIPStar.GapFormal.Dim17.Circuit.Bank
export MIPStar.GapFormal.ScalePrice.Circuit.Bank (
  I count left pull right val)
end MIPStar.GapFormal.Dim17.Circuit.Bank

namespace MIPStar.GapFormal.Dim17.Circuit.Can
export MIPStar.GapFormal.ScalePrice.Circuit.Can (
  map pair run)
end MIPStar.GapFormal.Dim17.Circuit.Can

namespace MIPStar.GapFormal.Dim17.Circuit.Formula
export MIPStar.GapFormal.ScalePrice.Circuit.Formula (
  add const scale sub sum)
end MIPStar.GapFormal.Dim17.Circuit.Formula

namespace MIPStar.GapFormal.Dim17.Circuit.Input
export MIPStar.GapFormal.ScalePrice.Circuit.Input (
  count free prod view)
end MIPStar.GapFormal.Dim17.Circuit.Input

namespace MIPStar.GapFormal.Dim17.Circuit.Input.Full
export MIPStar.GapFormal.ScalePrice.Circuit.Input.Full (
  prod)
end MIPStar.GapFormal.Dim17.Circuit.Input.Full

namespace MIPStar.GapFormal.Dim17.Circuit.Input.Has
export MIPStar.GapFormal.ScalePrice.Circuit.Input.Has (
  fst mono)
end MIPStar.GapFormal.Dim17.Circuit.Input.Has

namespace MIPStar.GapFormal.Dim17.Circuit.Legal
export MIPStar.GapFormal.ScalePrice.Circuit.Legal (
  free pull)
end MIPStar.GapFormal.Dim17.Circuit.Legal

namespace MIPStar.GapFormal.Dim17.Circuit.Lookup
export MIPStar.GapFormal.ScalePrice.Circuit.Lookup (
  congr map mono pair)
end MIPStar.GapFormal.Dim17.Circuit.Lookup

namespace MIPStar.GapFormal.Dim17.Circuit.Rate
export MIPStar.GapFormal.ScalePrice.Circuit.Rate (
  tail)
end MIPStar.GapFormal.Dim17.Circuit.Rate

namespace MIPStar.GapFormal.Dim17.Circuit.Rules
export MIPStar.GapFormal.ScalePrice.Circuit.Rules (
  both err)
end MIPStar.GapFormal.Dim17.Circuit.Rules

namespace MIPStar.GapFormal.Dim17.Circuit.Seen
export MIPStar.GapFormal.ScalePrice.Circuit.Seen (
  add congr const gate mono mul pull root scale sub sum view)
end MIPStar.GapFormal.Dim17.Circuit.Seen

namespace MIPStar.GapFormal.Dim17.Circuit.Stored
export MIPStar.GapFormal.ScalePrice.Circuit.Stored (
  mono pow sq)
end MIPStar.GapFormal.Dim17.Circuit.Stored

namespace MIPStar.GapFormal.Dim17.Circuit.View
export MIPStar.GapFormal.ScalePrice.Circuit.View (
  add congr const fst mono pair pull sub sum)
end MIPStar.GapFormal.Dim17.Circuit.View

namespace MIPStar.GapFormal.Dim17.Claims
export MIPStar.GapFormal.ScalePrice.Claims (
  first)
end MIPStar.GapFormal.Dim17.Claims

namespace MIPStar.GapFormal.Dim17.Codes
export MIPStar.GapFormal.ScalePrice.Codes (
  bound coordinates factor free mono select weighted)
end MIPStar.GapFormal.Dim17.Codes

namespace MIPStar.GapFormal.Dim17.Codes.Adjacent
export MIPStar.GapFormal.ScalePrice.Codes.Adjacent (
  amount count fits initial product step value weight)
end MIPStar.GapFormal.Dim17.Codes.Adjacent

namespace MIPStar.GapFormal.Dim17.Codes.Block
export MIPStar.GapFormal.ScalePrice.Codes.Block (
  affine base piece price score shift)
end MIPStar.GapFormal.Dim17.Codes.Block

namespace MIPStar.GapFormal.Dim17.Codes.Highest
export MIPStar.GapFormal.ScalePrice.Codes.Highest (
  const mul prod scale sum)
end MIPStar.GapFormal.Dim17.Codes.Highest

namespace MIPStar.GapFormal.Dim17.Codes.Source
export MIPStar.GapFormal.ScalePrice.Codes.Source (
  A B G cubic free gap loss rational recover run weighted α β)
end MIPStar.GapFormal.Dim17.Codes.Source

namespace MIPStar.GapFormal.Dim17.Coin
export MIPStar.GapFormal.ScalePrice.Coin (
  bad count failure kept loss mass pass rest single)
end MIPStar.GapFormal.Dim17.Coin

namespace MIPStar.GapFormal.Dim17.Correction
export MIPStar.GapFormal.ScalePrice.Correction (
  avg avg_eq avg_nn avg_univ avg_zero exists_le_avg initial_rate next_rate ordered
  real_size reserve reserve_next reserve_start reserved select step trim trim_le
  trim_mean trim_size trim_sub)
end MIPStar.GapFormal.Dim17.Correction

namespace MIPStar.GapFormal.Dim17.Curve
export MIPStar.GapFormal.ScalePrice.Curve (
  J P equiv_var fraction score_sq transfer young)
end MIPStar.GapFormal.Dim17.Curve

namespace MIPStar.GapFormal.Dim17.Decoder
export MIPStar.GapFormal.ScalePrice.Decoder (
  failure reverse reversed_event right_orth)
end MIPStar.GapFormal.Dim17.Decoder

namespace MIPStar.GapFormal.Dim17.Decoder.Addresses
export MIPStar.GapFormal.ScalePrice.Decoder.Addresses (
  G f free g gap nonzero p rational s t α β)
end MIPStar.GapFormal.Dim17.Decoder.Addresses

namespace MIPStar.GapFormal.Dim17.Detection
export MIPStar.GapFormal.ScalePrice.Detection (
  E R T a bound d f mass mean p success var ι)
end MIPStar.GapFormal.Dim17.Detection

namespace MIPStar.GapFormal.Dim17.Encoding
export MIPStar.GapFormal.ScalePrice.Encoding (
  Fits Joint accepted active block column compare decoded first fits joint left project
  residual right second slots test)
end MIPStar.GapFormal.Dim17.Encoding

namespace MIPStar.GapFormal.Dim17.Encoding.Agreement
export MIPStar.GapFormal.ScalePrice.Encoding.Agreement (
  A B)
end MIPStar.GapFormal.Dim17.Encoding.Agreement

namespace MIPStar.GapFormal.Dim17.Encoding.Lift
export MIPStar.GapFormal.ScalePrice.Encoding.Lift (
  agree correct)
end MIPStar.GapFormal.Dim17.Encoding.Lift

namespace MIPStar.GapFormal.Dim17.Encoding.Match
export MIPStar.GapFormal.ScalePrice.Encoding.Match (
  flip)
end MIPStar.GapFormal.Dim17.Encoding.Match

namespace MIPStar.GapFormal.Dim17.Enlarge
export MIPStar.GapFormal.ScalePrice.Enlarge (
  compressed diff joint left prices proj push rest right stop variation)
end MIPStar.GapFormal.Dim17.Enlarge

namespace MIPStar.GapFormal.Dim17.EventPrice
export MIPStar.GapFormal.ScalePrice.EventPrice (
  point price rate)
end MIPStar.GapFormal.Dim17.EventPrice

namespace MIPStar.GapFormal.Dim17.Feed
export MIPStar.GapFormal.ScalePrice.Feed (
  Bits Book J draw geometry hit nonzero onLine one pieces reads report second side spread
  twice)
end MIPStar.GapFormal.Dim17.Feed

namespace MIPStar.GapFormal.Dim17.Feed.Access
export MIPStar.GapFormal.ScalePrice.Feed.Access (
  down pair proj restore)
end MIPStar.GapFormal.Dim17.Feed.Access

namespace MIPStar.GapFormal.Dim17.Feed.Front
export MIPStar.GapFormal.ScalePrice.Feed.Front (
  G c d e free h p r total)
end MIPStar.GapFormal.Dim17.Feed.Front

namespace MIPStar.GapFormal.Dim17.Feed.Width
export MIPStar.GapFormal.ScalePrice.Feed.Width (
  answer geo pair weight)
end MIPStar.GapFormal.Dim17.Feed.Width

namespace MIPStar.GapFormal.Dim17.Fees
export MIPStar.GapFormal.ScalePrice.Fees (
  cross cross_cost fee g half line lines loss price sep)
end MIPStar.GapFormal.Dim17.Fees

namespace MIPStar.GapFormal.Dim17.FiniteOdds
export MIPStar.GapFormal.ScalePrice.FiniteOdds (
  bind map oriented product uniform)
end MIPStar.GapFormal.Dim17.FiniteOdds

namespace MIPStar.GapFormal.Dim17.First
export MIPStar.GapFormal.ScalePrice.First (
  agrees along gate individual keep letter line original part recover root scale select
  separate slot symm total value)
end MIPStar.GapFormal.Dim17.First

namespace MIPStar.GapFormal.Dim17.First.Arc
export MIPStar.GapFormal.ScalePrice.First.Arc (
  Covers Line View both claim compress cross err err_nn fraction hit key lines miss
  ordered orientation paid post rev single start)
end MIPStar.GapFormal.Dim17.First.Arc

namespace MIPStar.GapFormal.Dim17.First.Arc.View
export MIPStar.GapFormal.ScalePrice.First.Arc.View (
  full line)
end MIPStar.GapFormal.Dim17.First.Arc.View

namespace MIPStar.GapFormal.Dim17.First.RateCert
export MIPStar.GapFormal.ScalePrice.First.RateCert (
  cutoff)
end MIPStar.GapFormal.Dim17.First.RateCert

namespace MIPStar.GapFormal.Dim17.First.Root
export MIPStar.GapFormal.ScalePrice.First.Root (
  high injective select val)
end MIPStar.GapFormal.Dim17.First.Root

namespace MIPStar.GapFormal.Dim17.First.Slot
export MIPStar.GapFormal.ScalePrice.First.Slot (
  Codes Prompt actual average balance contract correct cost count cover draw exceptional
  fee four head insert joint keep law loss_eq lower mode pair report retain side single
  slot start tail test total turn twice)
end MIPStar.GapFormal.Dim17.First.Slot

namespace MIPStar.GapFormal.Dim17.First.Slot.Mode
export MIPStar.GapFormal.ScalePrice.First.Slot.Mode (
  full line)
end MIPStar.GapFormal.Dim17.First.Slot.Mode

namespace MIPStar.GapFormal.Dim17.First.Slot.Shown
export MIPStar.GapFormal.ScalePrice.First.Slot.Shown (
  aligned direction full line lines)
end MIPStar.GapFormal.Dim17.First.Slot.Shown

namespace MIPStar.GapFormal.Dim17.First.Stage
export MIPStar.GapFormal.ScalePrice.First.Stage (
  bill changeAt charge chi cross hash hidden initial mean mean_le roots separate slice)
end MIPStar.GapFormal.Dim17.First.Stage

namespace MIPStar.GapFormal.Dim17.First.Stage.Rules
export MIPStar.GapFormal.ScalePrice.First.Stage.Rules (
  bad base correction cover due edge fee high hit hits individual large lost mismatch
  paid poly price rare rate slope start stop track transfer two y)
end MIPStar.GapFormal.Dim17.First.Stage.Rules

namespace MIPStar.GapFormal.Dim17.Focus
export MIPStar.GapFormal.ScalePrice.Focus (
  C E correction m pay pos proj variation w)
end MIPStar.GapFormal.Dim17.Focus

namespace MIPStar.GapFormal.Dim17.Forward
export MIPStar.GapFormal.ScalePrice.Forward (
  split transfer)
end MIPStar.GapFormal.Dim17.Forward

namespace MIPStar.GapFormal.Dim17.Grove
export MIPStar.GapFormal.ScalePrice.Grove (
  B_nn Costs combine_two compress_order cutoffA cutoffB cutoff_cap defectOp defect_pos
  discard edge edge_nn effect_square factor fc fc_herm fc_id fc_le fc_point first
  flip_pair four h h_pos half_price ip_pos leakage_eq mean_paid move_var onlyL onlyR
  pinch_mix pinch_sub power_loss power_sandwich quadratic rate ratio ratio_cap ratio_nn
  reflect_le residual_cap retain_cap retain_gap retain_lower retention root_split
  root_two sandwich_le second sparse_mean spectrum_lower spectrum_upper supported total
  weightAll weightedState weighted_jensen weighted_mono weighted_trace)
end MIPStar.GapFormal.Dim17.Grove

namespace MIPStar.GapFormal.Dim17.Grove.Bill
export MIPStar.GapFormal.ScalePrice.Grove.Bill (
  F₀ G₀ Paid absorb active active_price a₁ b_neg bound bp b₁ ce ce_pos coeff combined
  cost cv c₀ expense feedback f₀ g_le g_pos gain head initial joint keep limit line_bound
  mult pay powerRatio q₁ slope span span_pos t tail total u u_pos unroll upper
  upper_bound w w_pos wedge wedge_nn z θ θ_pos κ₀)
end MIPStar.GapFormal.Dim17.Grove.Bill

namespace MIPStar.GapFormal.Dim17.Grove.Block
export MIPStar.GapFormal.ScalePrice.Grove.Block (
  Paired avgfull avgfull_var avglost bessel blend centered cond cond_bound cond_lost
  cross delta distance ends fee flat_mix full joint_scalar leak lost lost_cap mpos
  off_cost part_le part_pos resolve rest scalar sep separate shift sq_scale sq_trace varM
  var_flat weighted young)
end MIPStar.GapFormal.Dim17.Grove.Block

namespace MIPStar.GapFormal.Dim17.Grove.Block.Paired
export MIPStar.GapFormal.ScalePrice.Grove.Block.Paired (
  cross lhs rhs)
end MIPStar.GapFormal.Dim17.Grove.Block.Paired

namespace MIPStar.GapFormal.Dim17.Grove.Cloud
export MIPStar.GapFormal.ScalePrice.Grove.Cloud (
  split_inner var_sub)
end MIPStar.GapFormal.Dim17.Grove.Cloud

namespace MIPStar.GapFormal.Dim17.Grove.Costs
export MIPStar.GapFormal.ScalePrice.Grove.Costs (
  bound cover plus root scale)
end MIPStar.GapFormal.Dim17.Grove.Costs

namespace MIPStar.GapFormal.Dim17.Grove.Decode
export MIPStar.GapFormal.ScalePrice.Grove.Decode (
  Incidence Rank Shape affinity agrees agrees_le alt1 alt2 apart atom_le average_signed
  avg_dist avg_inner avg_mass best best_cap champion closest compare_symbol cov_price
  delta diff direct dist dist_eq dist_moment dist_pos down down_contract down_inner
  down_mass excess_pos extra flat flat_bound flat_desc fluct fluct_pos gamma home
  incompatible inner inner_avg inner_self left left_dist left_inner left_mass limit main
  major mass mass_cap meanV miss miss_nn miss_swap miss_tri moment_pair one outside
  padded_top profile rad_ok radius random_excess random_fibre random_sorted rank_main
  rest rest_mean reverse_dist right root_price row_shape second shape_mass shape_mean
  signedHit signedMean slack slack_ok spread spread_mean supported two two_classes
  weight_max)
end MIPStar.GapFormal.Dim17.Grove.Decode

namespace MIPStar.GapFormal.Dim17.Grove.Decode.Incidence
export MIPStar.GapFormal.ScalePrice.Grove.Decode.Incidence (
  points)
end MIPStar.GapFormal.Dim17.Grove.Decode.Incidence

namespace MIPStar.GapFormal.Dim17.Grove.Decode.Shape
export MIPStar.GapFormal.ScalePrice.Grove.Decode.Shape (
  bp lp lu pos total)
end MIPStar.GapFormal.Dim17.Grove.Decode.Shape

namespace MIPStar.GapFormal.Dim17.Grove.Decode.Support
export MIPStar.GapFormal.ScalePrice.Grove.Decode.Support (
  cost high line)
end MIPStar.GapFormal.Dim17.Grove.Decode.Support

namespace MIPStar.GapFormal.Dim17.Grove.Flow
export MIPStar.GapFormal.ScalePrice.Grove.Flow (
  above_le above_orth c_pos cash cash_low cash_pos cash_zero centered clipped
  clipped_cont co_contract compact_mass cont_cost cont_trace cost cost_initial cost_shift
  cubic cubic_of_ge cubic_of_le decay decay_lt decay_pos defect_pay deficit deficit_cont
  deficit_pinch deficit_trace demand demand_le domain domain_bound domain_compact
  domain_zero drift_atom enter excess excess_eq excess_pos excess_support f_pos fc_comp
  fc_first fc_second first first_pos first_support in_domain initial initial_pos
  initial_upper kappa_pos lam_pos left_shift linear_vanish local_after local_defect
  motion motion_eq motion_share mult_pos negSide norm_shift part part_mass part_pos
  part_sum pinch_shift pinch_total polar_mass radius recover refund refund_cap
  reserve_price return_far reward_initial reward_shift scatter second second_box
  second_pos second_zero self_refund shortfall slack small_two spectral spectral_cont
  spectral_eq spend spend_pos spend_price sq_shift square_pos stretch toll toll_eq
  tr_flip turnAt turn_high two_cross zero_mass)
end MIPStar.GapFormal.Dim17.Grove.Flow

namespace MIPStar.GapFormal.Dim17.Grove.Harmonic
export MIPStar.GapFormal.ScalePrice.Grove.Harmonic (
  Exact Link Rule Scheme absorb aggregate bary_nn barycenter coeff deduction dist
  embedded exact_scheme excess excess_eq gap gapCost gap_cap gap_cap' image kept
  leak_mean lift_avg line_bound' localCost local_joint local_move local_nn local_trace
  norm_moment offset reduce reduce_one reduce_pos reduce_sum relief relief_eq reserve
  retained sample sample_pos scatter scatter_cap settle side slice slope spectrumList)
end MIPStar.GapFormal.Dim17.Grove.Harmonic

namespace MIPStar.GapFormal.Dim17.Grove.Harmonic.Link
export MIPStar.GapFormal.ScalePrice.Grove.Harmonic.Link (
  l r)
end MIPStar.GapFormal.Dim17.Grove.Harmonic.Link

namespace MIPStar.GapFormal.Dim17.Grove.Harmonic.Rule
export MIPStar.GapFormal.ScalePrice.Grove.Harmonic.Rule (
  piece total)
end MIPStar.GapFormal.Dim17.Grove.Harmonic.Rule

namespace MIPStar.GapFormal.Dim17.Grove.Harmonic.Scheme
export MIPStar.GapFormal.ScalePrice.Grove.Harmonic.Scheme (
  scale toGrid)
end MIPStar.GapFormal.Dim17.Grove.Harmonic.Scheme

namespace MIPStar.GapFormal.Dim17.Grove.Penalty
export MIPStar.GapFormal.ScalePrice.Grove.Penalty (
  Primitive affine baseFee fee high mid quadratic retained slope_nn)
end MIPStar.GapFormal.Dim17.Grove.Penalty

namespace MIPStar.GapFormal.Dim17.Grove.Penalty.Certificate
export MIPStar.GapFormal.ScalePrice.Grove.Penalty.Certificate (
  compare poly pos)
end MIPStar.GapFormal.Dim17.Grove.Penalty.Certificate

namespace MIPStar.GapFormal.Dim17.Grove.Penalty.Pair
export MIPStar.GapFormal.ScalePrice.Grove.Penalty.Pair (
  p q)
end MIPStar.GapFormal.Dim17.Grove.Penalty.Pair

namespace MIPStar.GapFormal.Dim17.Grove.Penalty.Primitive
export MIPStar.GapFormal.ScalePrice.Grove.Penalty.Primitive (
  cons nil)
end MIPStar.GapFormal.Dim17.Grove.Penalty.Primitive

namespace MIPStar.GapFormal.Dim17.Grove.Penalty.Primitive.below
export MIPStar.GapFormal.ScalePrice.Grove.Penalty.Primitive.below (
  cons nil)
end MIPStar.GapFormal.Dim17.Grove.Penalty.Primitive.below

namespace MIPStar.GapFormal.Dim17.Grove.Prompt
export MIPStar.GapFormal.ScalePrice.Grove.Prompt (
  absorb cut_bound fixed mean retain single)
end MIPStar.GapFormal.Dim17.Grove.Prompt

namespace MIPStar.GapFormal.Dim17.Grove.Ramp
export MIPStar.GapFormal.ScalePrice.Grove.Ramp (
  Fits Grid J Regular approximate_derivative bary bary_cont bary_d bary_weight boundary
  boundary_cont boundary_zero compare continuous_r continuous_tr continuous_w cut_cont
  cut_d cut_le cut_nn cut_w dr eulerTerm euler_error exact_grid factor fc_cons fc_zero
  first flat hard hard_nn mass_pinched mean_contraction ordered poly poly_diff potential
  potentialSlope potential_equation potential_integral pricePrimitive priceSlope
  price_add price_equation quad_trace radius regular_bary regular_hard retained_cont
  retained_zero reward root root_pos rs scale score second slope slope_cont slope_price
  speed test trace_error trace_first trace_pair trace_second volumeWeight weight_nn
  weighted_limit)
end MIPStar.GapFormal.Dim17.Grove.Ramp

namespace MIPStar.GapFormal.Dim17.Grove.Ramp.Fits
export MIPStar.GapFormal.ScalePrice.Grove.Ramp.Fits (
  joint mass pos square sub)
end MIPStar.GapFormal.Dim17.Grove.Ramp.Fits

namespace MIPStar.GapFormal.Dim17.Grove.Ramp.Grid
export MIPStar.GapFormal.ScalePrice.Grove.Ramp.Grid (
  add avg cong draw inside lift mono mul n nonneg normInt norm_add norm_draw norm_mul
  norm_nn pos rescale sub sum w)
end MIPStar.GapFormal.Dim17.Grove.Ramp.Grid

namespace MIPStar.GapFormal.Dim17.Grove.Ramp.Rate
export MIPStar.GapFormal.ScalePrice.Grove.Ramp.Rate (
  mul)
end MIPStar.GapFormal.Dim17.Grove.Ramp.Rate

namespace MIPStar.GapFormal.Dim17.Grove.Raw
export MIPStar.GapFormal.ScalePrice.Grove.Raw (
  Cloud Gate Paid Probe Static actual_bad all_active average bill bound driftSum
  drift_bound err err_pos failure fixed from_motion miss miss_nn move_nn moved moving
  moving_cost one_active oriented remoteChange remote_cap remote_mean remote_nn
  remote_total slope static_from_tests sufficient)
end MIPStar.GapFormal.Dim17.Grove.Raw

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Cloud
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Cloud (
  cost gate inside response uniform)
end MIPStar.GapFormal.Dim17.Grove.Raw.Cloud

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Cut
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Cut (
  cut_bound)
end MIPStar.GapFormal.Dim17.Grove.Raw.Cut

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Fault
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Fault (
  Apart agree ceiling charge claim cost debit debit_block debit_sum debt debt_bound
  equal_wrong err_orth expand firstP floor free full hidden joint loss paid paid_sum
  penalty scalar slot upper)
end MIPStar.GapFormal.Dim17.Grove.Raw.Fault

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Gate
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Gate (
  J J_le J_pos M M_le M_pos Q Q_M accepted apply_Q bad bad_add bad_eq bad_le bad_move
  bad_nn expected few hit missed_mean on_mean orth p prob prob_le prob_nn sampled
  sampled_var test)
end MIPStar.GapFormal.Dim17.Grove.Raw.Gate

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Probe
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Probe (
  Q absorb collision observed)
end MIPStar.GapFormal.Dim17.Grove.Raw.Probe

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Review
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Review (
  across rare response_mean screen screen_cost screen_mean single)
end MIPStar.GapFormal.Dim17.Grove.Raw.Review

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Sample
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Sample (
  line_bound')
end MIPStar.GapFormal.Dim17.Grove.Raw.Sample

namespace MIPStar.GapFormal.Dim17.Grove.Raw.Slots
export MIPStar.GapFormal.ScalePrice.Grove.Raw.Slots (
  along along_bound centered cov dist_nn distance incidence inner lineVar mass pair
  point_motion sampled single variance)
end MIPStar.GapFormal.Dim17.Grove.Raw.Slots

namespace MIPStar.GapFormal.Dim17.Grove.Score
export MIPStar.GapFormal.ScalePrice.Grove.Score (
  bar compare den_pos density_cs edge gain k_pos rate slope slope_nn)
end MIPStar.GapFormal.Dim17.Grove.Score

namespace MIPStar.GapFormal.Dim17.Hash
export MIPStar.GapFormal.ScalePrice.Hash (
  Bits FunctionSet K add average bar chi collision column compress cross fits fixed hit
  indicator one projection slot_factor split step sub tr trace_pair two uniform)
end MIPStar.GapFormal.Dim17.Hash

namespace MIPStar.GapFormal.Dim17.Incidence
export MIPStar.GapFormal.ScalePrice.Incidence (
  Chart Design Label Plane active count energy hit marginal mass nn off p part positive
  rare select tail zero_mass)
end MIPStar.GapFormal.Dim17.Incidence

namespace MIPStar.GapFormal.Dim17.Incidence.Chart
export MIPStar.GapFormal.ScalePrice.Incidence.Chart (
  bound card point slot slots)
end MIPStar.GapFormal.Dim17.Incidence.Chart

namespace MIPStar.GapFormal.Dim17.Incidence.Design
export MIPStar.GapFormal.ScalePrice.Incidence.Design (
  balance chart d density factor left plane point price q right u w)
end MIPStar.GapFormal.Dim17.Incidence.Design

namespace MIPStar.GapFormal.Dim17.Incidence.Pairing
export MIPStar.GapFormal.ScalePrice.Incidence.Pairing (
  injective pull value)
end MIPStar.GapFormal.Dim17.Incidence.Pairing

namespace MIPStar.GapFormal.Dim17.Incidence.Plane
export MIPStar.GapFormal.ScalePrice.Incidence.Plane (
  combined joint offset u w)
end MIPStar.GapFormal.Dim17.Incidence.Plane

namespace MIPStar.GapFormal.Dim17.Incidence.Split
export MIPStar.GapFormal.ScalePrice.Incidence.Split (
  draw nonzero outside plane rest second tail)
end MIPStar.GapFormal.Dim17.Incidence.Split

namespace MIPStar.GapFormal.Dim17.Incidence.Vectors
export MIPStar.GapFormal.ScalePrice.Incidence.Vectors (
  expand first free one plane scale w)
end MIPStar.GapFormal.Dim17.Incidence.Vectors

namespace MIPStar.GapFormal.Dim17.Inspected
export MIPStar.GapFormal.ScalePrice.Inspected (
  H U cost normalized positive test variance w)
end MIPStar.GapFormal.Dim17.Inspected

namespace MIPStar.GapFormal.Dim17.Leakage
export MIPStar.GapFormal.ScalePrice.Leakage (
  Apart apply_mix at_all at_merge at_self avg avg_comm avg_wrong bill block charge
  coarse_comm commute_apply compressed correct direct effect energy erase_bill
  except_slot gather gather_pinched iz leak leak_nn main mix_comm numerator other pass
  pinch_commutes povm_cap resolve right right_orth self slice slice_cap split square
  sum_sq total zi)
end MIPStar.GapFormal.Dim17.Leakage

namespace MIPStar.GapFormal.Dim17.Leakage.Scan
export MIPStar.GapFormal.ScalePrice.Leakage.Scan (
  denominator)
end MIPStar.GapFormal.Dim17.Leakage.Scan

namespace MIPStar.GapFormal.Dim17.Ledger
export MIPStar.GapFormal.ScalePrice.Ledger (
  A B C I J P measured pos radius rest)
end MIPStar.GapFormal.Dim17.Ledger

namespace MIPStar.GapFormal.Dim17.Ledger.Transcript
export MIPStar.GapFormal.ScalePrice.Ledger.Transcript (
  cover error root)
end MIPStar.GapFormal.Dim17.Ledger.Transcript

namespace MIPStar.GapFormal.Dim17.Lists
export MIPStar.GapFormal.ScalePrice.Lists (
  cells count factor hit push rate select uniform weights)
end MIPStar.GapFormal.Dim17.Lists

namespace MIPStar.GapFormal.Dim17.LocalTests
export MIPStar.GapFormal.ScalePrice.LocalTests (
  I J P Valid batch line line_motion mid price_pos priced side)
end MIPStar.GapFormal.Dim17.LocalTests

namespace MIPStar.GapFormal.Dim17.LocalTests.Valid
export MIPStar.GapFormal.ScalePrice.LocalTests.Valid (
  batches lines)
end MIPStar.GapFormal.Dim17.LocalTests.Valid

namespace MIPStar.GapFormal.Dim17.Marginals
export MIPStar.GapFormal.ScalePrice.Marginals (
  left right)
end MIPStar.GapFormal.Dim17.Marginals

namespace MIPStar.GapFormal.Dim17.Menu
export MIPStar.GapFormal.ScalePrice.Menu (
  A B C I J P Valid act active avg_eq center expand left pair price_eq raw_nn reverse
  right side slot spread total ν)
end MIPStar.GapFormal.Dim17.Menu

namespace MIPStar.GapFormal.Dim17.Menu.Profile
export MIPStar.GapFormal.ScalePrice.Menu.Profile (
  both)
end MIPStar.GapFormal.Dim17.Menu.Profile

namespace MIPStar.GapFormal.Dim17.Menu.Rational
export MIPStar.GapFormal.ScalePrice.Menu.Rational (
  a b c i j p side)
end MIPStar.GapFormal.Dim17.Menu.Rational

namespace MIPStar.GapFormal.Dim17.Menu.Typed
export MIPStar.GapFormal.ScalePrice.Menu.Typed (
  apply centered const joint left mean right)
end MIPStar.GapFormal.Dim17.Menu.Typed

namespace MIPStar.GapFormal.Dim17.Menu.Valid
export MIPStar.GapFormal.ScalePrice.Menu.Valid (
  a b c i j p)
end MIPStar.GapFormal.Dim17.Menu.Valid

namespace MIPStar.GapFormal.Dim17.Mixing
export MIPStar.GapFormal.ScalePrice.Mixing (
  avg contract pullback_mean var)
end MIPStar.GapFormal.Dim17.Mixing

namespace MIPStar.GapFormal.Dim17.Odds
export MIPStar.GapFormal.ScalePrice.Odds (
  add half mul sum zero)
end MIPStar.GapFormal.Dim17.Odds

namespace MIPStar.GapFormal.Dim17.Optimize
export MIPStar.GapFormal.ScalePrice.Optimize (
  Solution amount compress domain expand frobenius_zero marginal objective)
end MIPStar.GapFormal.Dim17.Optimize

namespace MIPStar.GapFormal.Dim17.Optimize.Solution
export MIPStar.GapFormal.ScalePrice.Optimize.Solution (
  T Z full lower slack)
end MIPStar.GapFormal.Dim17.Optimize.Solution

namespace MIPStar.GapFormal.Dim17.Origins
export MIPStar.GapFormal.ScalePrice.Origins (
  center left offset right score variance)
end MIPStar.GapFormal.Dim17.Origins

namespace MIPStar.GapFormal.Dim17.Origins.Margins
export MIPStar.GapFormal.ScalePrice.Origins.Margins (
  balance batch line)
end MIPStar.GapFormal.Dim17.Origins.Margins

namespace MIPStar.GapFormal.Dim17.Panel
export MIPStar.GapFormal.ScalePrice.Panel (
  Paid bound cross mass price score side)
end MIPStar.GapFormal.Dim17.Panel

namespace MIPStar.GapFormal.Dim17.Panel.Charges
export MIPStar.GapFormal.ScalePrice.Panel.Charges (
  Valid due joint paid total)
end MIPStar.GapFormal.Dim17.Panel.Charges

namespace MIPStar.GapFormal.Dim17.Panel.Face
export MIPStar.GapFormal.ScalePrice.Panel.Face (
  report)
end MIPStar.GapFormal.Dim17.Panel.Face

namespace MIPStar.GapFormal.Dim17.Panel.Paid
export MIPStar.GapFormal.ScalePrice.Panel.Paid (
  hc hw limit plus single)
end MIPStar.GapFormal.Dim17.Panel.Paid

namespace MIPStar.GapFormal.Dim17.Passage
export MIPStar.GapFormal.ScalePrice.Passage (
  across both change charge count difference evaluate first fixed lower merged pair
  reverse run shift triangle unroll)
end MIPStar.GapFormal.Dim17.Passage

namespace MIPStar.GapFormal.Dim17.Passage.Fiber
export MIPStar.GapFormal.ScalePrice.Passage.Fiber (
  factor sample)
end MIPStar.GapFormal.Dim17.Passage.Fiber

namespace MIPStar.GapFormal.Dim17.PathMass
export MIPStar.GapFormal.ScalePrice.PathMass (
  average bad bad_nn cover edge edge_nn incoming measured radius)
end MIPStar.GapFormal.Dim17.PathMass

namespace MIPStar.GapFormal.Dim17.Plane
export MIPStar.GapFormal.ScalePrice.Plane (
  Bounds Fits Grid Margin Nearest Table asymmetric bad bad_rate balance block cells cost
  cost_symm cost_tri count cross_cost cutoff cuts dev dev_mean ell ellipse exceptional
  far fits_cells gap gap_cap gap_rate gap_rev gap_symm gap_tri large project rate rate_eq
  rate_nn rectangle represent rev sep separated split swapped)
end MIPStar.GapFormal.Dim17.Plane

namespace MIPStar.GapFormal.Dim17.Plane.Limits
export MIPStar.GapFormal.ScalePrice.Plane.Limits (
  cells ellipse margins relative)
end MIPStar.GapFormal.Dim17.Plane.Limits

namespace MIPStar.GapFormal.Dim17.Plane.Nearest
export MIPStar.GapFormal.ScalePrice.Plane.Nearest (
  fits le mean)
end MIPStar.GapFormal.Dim17.Plane.Nearest

namespace MIPStar.GapFormal.Dim17.Prism
export MIPStar.GapFormal.ScalePrice.Prism (
  Block Design P Slot aggregate charge count covers design diff distinct expand extra
  factor full home kept left lost off pair points project recover rotate separate sub
  turn twice)
end MIPStar.GapFormal.Dim17.Prism

namespace MIPStar.GapFormal.Dim17.Prism.Design
export MIPStar.GapFormal.ScalePrice.Prism.Design (
  R joint p rational single)
end MIPStar.GapFormal.Dim17.Prism.Design

namespace MIPStar.GapFormal.Dim17.Prism.Tickets
export MIPStar.GapFormal.ScalePrice.Prism.Tickets (
  L T expected fits law total w)
end MIPStar.GapFormal.Dim17.Prism.Tickets

namespace MIPStar.GapFormal.Dim17.Reference
export MIPStar.GapFormal.ScalePrice.Reference (
  Local dot down evaluate full line main modes shift single slice split)
end MIPStar.GapFormal.Dim17.Reference

namespace MIPStar.GapFormal.Dim17.Reference.Applied
export MIPStar.GapFormal.ScalePrice.Reference.Applied (
  prod)
end MIPStar.GapFormal.Dim17.Reference.Applied

namespace MIPStar.GapFormal.Dim17.Reference.Knows
export MIPStar.GapFormal.ScalePrice.Reference.Knows (
  comp congr fst mono)
end MIPStar.GapFormal.Dim17.Reference.Knows

namespace MIPStar.GapFormal.Dim17.Reserve
export MIPStar.GapFormal.ScalePrice.Reserve (
  Valid a b d e h l u z α β)
end MIPStar.GapFormal.Dim17.Reserve

namespace MIPStar.GapFormal.Dim17.Reserve.Valid
export MIPStar.GapFormal.ScalePrice.Reserve.Valid (
  center correction cross failure first full hp i j line measured p paid pair positive
  rate second split success)
end MIPStar.GapFormal.Dim17.Reserve.Valid

namespace MIPStar.GapFormal.Dim17.Run
export MIPStar.GapFormal.ScalePrice.Run (
  G bound slot)
end MIPStar.GapFormal.Dim17.Run

namespace MIPStar.GapFormal.Dim17.Sampler
export MIPStar.GapFormal.ScalePrice.Sampler (
  Valid batch compared cross crossTerm draw failure_price full margins second through two)
end MIPStar.GapFormal.Dim17.Sampler

namespace MIPStar.GapFormal.Dim17.Sampler.Centers
export MIPStar.GapFormal.ScalePrice.Sampler.Centers (
  joint line)
end MIPStar.GapFormal.Dim17.Sampler.Centers

namespace MIPStar.GapFormal.Dim17.Sampler.Plan
export MIPStar.GapFormal.ScalePrice.Sampler.Plan (
  base head piece project split)
end MIPStar.GapFormal.Dim17.Sampler.Plan

namespace MIPStar.GapFormal.Dim17.Sampler.PointTest
export MIPStar.GapFormal.ScalePrice.Sampler.PointTest (
  law pair reverse value)
end MIPStar.GapFormal.Dim17.Sampler.PointTest

namespace MIPStar.GapFormal.Dim17.Sampler.PrefixRules
export MIPStar.GapFormal.ScalePrice.Sampler.PrefixRules (
  future key law prev report roots total)
end MIPStar.GapFormal.Dim17.Sampler.PrefixRules

namespace MIPStar.GapFormal.Dim17.Sampler.Rational
export MIPStar.GapFormal.ScalePrice.Sampler.Rational (
  batch j line p sample through)
end MIPStar.GapFormal.Dim17.Sampler.Rational

namespace MIPStar.GapFormal.Dim17.Sampler.Recovery
export MIPStar.GapFormal.ScalePrice.Sampler.Recovery (
  cutoff loss)
end MIPStar.GapFormal.Dim17.Sampler.Recovery

namespace MIPStar.GapFormal.Dim17.Sampler.StageBound
export MIPStar.GapFormal.ScalePrice.Sampler.StageBound (
  half mean price)
end MIPStar.GapFormal.Dim17.Sampler.StageBound

namespace MIPStar.GapFormal.Dim17.Sampler.Valid
export MIPStar.GapFormal.ScalePrice.Sampler.Valid (
  line localLaw)
end MIPStar.GapFormal.Dim17.Sampler.Valid

namespace MIPStar.GapFormal.Dim17.Second
export MIPStar.GapFormal.ScalePrice.Second (
  Point X Y a b budget cost cross excess fee free full gap tail total variance)
end MIPStar.GapFormal.Dim17.Second

namespace MIPStar.GapFormal.Dim17.Second.Names
export MIPStar.GapFormal.ScalePrice.Second.Names (
  a b)
end MIPStar.GapFormal.Dim17.Second.Names

namespace MIPStar.GapFormal.Dim17.SkipLaw
export MIPStar.GapFormal.ScalePrice.SkipLaw (
  eq total)
end MIPStar.GapFormal.Dim17.SkipLaw

namespace MIPStar.GapFormal.Dim17.Slot
export MIPStar.GapFormal.ScalePrice.Slot (
  left right)
end MIPStar.GapFormal.Dim17.Slot

namespace MIPStar.GapFormal.Dim17.Stack
export MIPStar.GapFormal.ScalePrice.Stack (
  E S cross delta dist dist_nn energy flip_sub full mismatch miss one orth reads separate
  total triangle vector_add)
end MIPStar.GapFormal.Dim17.Stack

namespace MIPStar.GapFormal.Dim17.Stack.Across
export MIPStar.GapFormal.ScalePrice.Stack.Across (
  both dist_eq good mismatch symm)
end MIPStar.GapFormal.Dim17.Stack.Across

namespace MIPStar.GapFormal.Dim17.StagePlay
export MIPStar.GapFormal.ScalePrice.StagePlay (
  choose column free loss pass)
end MIPStar.GapFormal.Dim17.StagePlay

namespace MIPStar.GapFormal.Dim17.Style
export MIPStar.GapFormal.ScalePrice.Style (
  batch full line)
end MIPStar.GapFormal.Dim17.Style

namespace MIPStar.GapFormal.Dim17.SumTest
export MIPStar.GapFormal.ScalePrice.SumTest (
  Degree Grid first initial post pre report total)
end MIPStar.GapFormal.Dim17.SumTest

namespace MIPStar.GapFormal.Dim17.SumTest.Cubic
export MIPStar.GapFormal.ScalePrice.SumTest.Cubic (
  add const scale sum)
end MIPStar.GapFormal.Dim17.SumTest.Cubic

namespace MIPStar.GapFormal.Dim17.SumTest.Degree
export MIPStar.GapFormal.ScalePrice.SumTest.Degree (
  add axes compose const identity letters mono mul pow propagate step substitute sum)
end MIPStar.GapFormal.Dim17.SumTest.Degree

namespace MIPStar.GapFormal.Dim17.Support
export MIPStar.GapFormal.ScalePrice.Support (
  covers pos positive)
end MIPStar.GapFormal.Dim17.Support

namespace MIPStar.GapFormal.Dim17.Tableau
export MIPStar.GapFormal.ScalePrice.Tableau (
  actual bad due fee free ordered select total)
end MIPStar.GapFormal.Dim17.Tableau

namespace MIPStar.GapFormal.Dim17.Tableau.Role
export MIPStar.GapFormal.ScalePrice.Tableau.Role (
  one two)
end MIPStar.GapFormal.Dim17.Tableau.Role

namespace MIPStar.GapFormal.Dim17.Tariff
export MIPStar.GapFormal.ScalePrice.Tariff (
  T c k pos)
end MIPStar.GapFormal.Dim17.Tariff

namespace MIPStar.GapFormal.Dim17.Tile
export MIPStar.GapFormal.ScalePrice.Tile (
  X Y applied branch budget cap cost difference fixed law left ordinary rate restore
  retained right s sample square t two uniform walsh)
end MIPStar.GapFormal.Dim17.Tile

namespace MIPStar.GapFormal.Dim17.Travel
export MIPStar.GapFormal.ScalePrice.Travel (
  Apart Scheme actual average bill branch cap center charge coeff compare cost cross
  delta diff energy herm joint measured mid moved other outside penalty penalty_le piece
  price recover residue restore separate spend split total transfer zero)
end MIPStar.GapFormal.Dim17.Travel

namespace MIPStar.GapFormal.Dim17.Travel.Apart
export MIPStar.GapFormal.ScalePrice.Travel.Apart (
  mult symm)
end MIPStar.GapFormal.Dim17.Travel.Apart

namespace MIPStar.GapFormal.Dim17.Travel.Scheme
export MIPStar.GapFormal.ScalePrice.Travel.Scheme (
  agree bad block test)
end MIPStar.GapFormal.Dim17.Travel.Scheme

namespace MIPStar.GapFormal.Dim17.Travel.Tags
export MIPStar.GapFormal.ScalePrice.Travel.Tags (
  answer)
end MIPStar.GapFormal.Dim17.Travel.Tags

namespace MIPStar.GapFormal.Dim17.Tune
export MIPStar.GapFormal.ScalePrice.Tune (
  bound)
end MIPStar.GapFormal.Dim17.Tune

namespace MIPStar.GapFormal.Dim17.Tuning
export MIPStar.GapFormal.ScalePrice.Tuning (
  A G H add drift left p right scale)
end MIPStar.GapFormal.Dim17.Tuning

namespace MIPStar.GapFormal.Dim17.W
export MIPStar.GapFormal.ScalePrice.W (
  A B C F I J L P R U both collision cutoff cutoff_range d drift_bound drift_le extra
  feedback h h_pos lineCut mid off positive ratio second s₀ total u wj work wp ν)
end MIPStar.GapFormal.Dim17.W

namespace MIPStar.GapFormal.Dim17.Wide
export MIPStar.GapFormal.ScalePrice.Wide (
  Alphabet Chart D D_eq FunctionOn Label Legal Outcome P P_mass R Reports Stable U U_mass
  V Z across across_mean across_var active after after_nn agree_mean along along_E
  along_loss along_opt answer bs change change_nn chart choose_first choose_next coarse
  column compared contract correct cov cov_lower cov_paid cov_price cov_upper d_bound
  d_pos dist_le distance distance_tri edge err errLine err_avg err_nn err_var error
  error_nn fail_cap fail_deviation fail_nn fail_var failure fee fine fine_line first_move
  full global_major good groupMean group_mass head_diff hit hit_tau hits improve
  improve_degree improve_shift incident incompatible internalVar internal_le jointDist
  jointMean joint_dist_eq joint_ge lineVar line_point localLaw loss lossAt loss_eq
  loss_le ls minimum mixed_cov mode modes moving name nearby nearest nearest_line other
  overall padded_mean pair param pay plane pointLaw point_head point_joint point_major
  points price quadratic r_shape rank_cap rank_ineq rank_jensen rank_main rate rawLoss
  raw_moment readAt reads recover report reserved restore reverse_dist root_price rotate
  run run_shift same_name secondMoment shift signed_small single slack slack_ok
  small_collision ss swapped tariff tariff_moment tau tau_cap tau_lt tau_nn through
  totalVar turn unchanged view view_dev view_gap word_err ws young_one young_sum z_shape
  zeta zeta_le zeta_lower zeta_nn zeta_square)
end MIPStar.GapFormal.Dim17.Wide

namespace MIPStar.GapFormal.Dim17.Wide.Chart
export MIPStar.GapFormal.ScalePrice.Wide.Chart (
  base change_eq charged geometry hit_eq incidence measured observed point_weight proj
  raw_eq report_weight scored slots weight)
end MIPStar.GapFormal.Dim17.Wide.Chart

namespace MIPStar.GapFormal.Dim17.Wide.Stable
export MIPStar.GapFormal.ScalePrice.Wide.Stable (
  bound count initial kept moved nonempty start trimmed update)
end MIPStar.GapFormal.Dim17.Wide.Stable

namespace MIPStar.GapFormal.Dim17.Wide.Two
export MIPStar.GapFormal.ScalePrice.Wide.Two (
  cutoff)
end MIPStar.GapFormal.Dim17.Wide.Two

namespace MIPStar.GapFormal.Dim17.Wire
export MIPStar.GapFormal.ScalePrice.Wire (
  BatchKey Digest Nine Prompt Seven batch coeff_at collision evalAt evaluate full line
  merged poly poly_degree root_set turn uniform_equiv uniform_prod)
end MIPStar.GapFormal.Dim17.Wire

namespace MIPStar.GapFormal.Dim17.Wire.Geometry
export MIPStar.GapFormal.ScalePrice.Wire.Geometry (
  post)
end MIPStar.GapFormal.Dim17.Wire.Geometry

namespace MIPStar.GapFormal.Dim17.Wire.Geometry.Bound
export MIPStar.GapFormal.ScalePrice.Wire.Geometry.Bound (
  cutoff loss)
end MIPStar.GapFormal.Dim17.Wire.Geometry.Bound

namespace MIPStar.GapFormal.Dim17.Wire.Protocol
export MIPStar.GapFormal.ScalePrice.Wire.Protocol (
  Book answer atSlot batches compress geometry hash initial lines point rational run
  scalar test total valid)
end MIPStar.GapFormal.Dim17.Wire.Protocol

namespace MIPStar.GapFormal.Dim17.Wire.Protocol.Book
export MIPStar.GapFormal.ScalePrice.Wire.Protocol.Book (
  after first reading sums)
end MIPStar.GapFormal.Dim17.Wire.Protocol.Book

namespace MIPStar.GapFormal.Dim17.Wire.Protocol.Edge
export MIPStar.GapFormal.ScalePrice.Wire.Protocol.Edge (
  A B C J P)
end MIPStar.GapFormal.Dim17.Wire.Protocol.Edge

namespace MIPStar.GapFormal.Dim17.Wire.Sizes
export MIPStar.GapFormal.ScalePrice.Wire.Sizes (
  answer volume x y)
end MIPStar.GapFormal.Dim17.Wire.Sizes

namespace MIPStar.GapFormal.Dim17.Wiring
export MIPStar.GapFormal.ScalePrice.Wiring (
  active actual axes choose compare controls covers cross fixed full group hash head
  inside left letters mode nonzero ordered pair point prev product right scalar select
  split test)
end MIPStar.GapFormal.Dim17.Wiring

namespace MIPStar.GapFormal.Dim17.Wiring.Active
export MIPStar.GapFormal.ScalePrice.Wiring.Active (
  line mono)
end MIPStar.GapFormal.Dim17.Wiring.Active

namespace MIPStar.GapFormal.Dim17.Wiring.Branch
export MIPStar.GapFormal.ScalePrice.Wiring.Branch (
  first point)
end MIPStar.GapFormal.Dim17.Wiring.Branch

namespace MIPStar.GapFormal.Dim17.Wiring.Kind
export MIPStar.GapFormal.ScalePrice.Wiring.Kind (
  full line)
end MIPStar.GapFormal.Dim17.Wiring.Kind

namespace MIPStar.GapFormal.Dim17.Wiring.Tables
export MIPStar.GapFormal.ScalePrice.Wiring.Tables (
  mono)
end MIPStar.GapFormal.Dim17.Wiring.Tables
