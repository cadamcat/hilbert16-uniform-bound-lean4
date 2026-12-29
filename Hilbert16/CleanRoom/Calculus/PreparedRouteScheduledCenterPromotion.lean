import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotionReference
/-! # The calibrated promotion as an independent lift -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

namespace PromotionReference

variable {R} (U : R.PromotionReference)
  {Q : ScheduledPromotionReplay U.change.result
    (packetOrdinaryFlag U.change.result.field.core U.change.result.anchors) U.values}
  (Y₀ : Q.Calibrated)

def unitValue : ℝ := |Y₀.factor Q.result.b|

theorem positive : 0 < U.unitValue Y₀ := by
  apply abs_pos.mpr
  unfold ScheduledPromotionReplay.Calibrated.factor
  exact mul_ne_zero (by cases Q.sign <;> simp [lateralSign]) (Real.exp_pos _).ne'

def scaled (a : ℕ) := V.width.value (R.clock a) / U.unitValue Y₀

theorem limit :
    Tendsto (fun a => Q.result.field.monomial Q.actualExponent (Q.result.anchors.point a) /
      U.scaled Y₀ (U.selected (Q.clock (Q.selected a)))) atTop (𝓝 1) := by
  have cont : Continuous Y₀.factor := by unfold ScheduledPromotionReplay.Calibrated.factor; fun_prop
  have factor := ((cont.tendsto Q.result.b).comp Q.result.anchors.ordinary_converges).abs
  have positive := U.positive Y₀
  have limit := (tendsto_const_nhds (x := U.unitValue Y₀)).div factor positive.ne'
  change Tendsto _ _ (𝓝 (U.unitValue Y₀ / U.unitValue Y₀)) at limit
  rw [div_self positive.ne'] at limit
  refine limit.congr fun a => ?_
  let x := Q.result.anchors.point a
  let m := Q.result.field.monomial Q.actualExponent x
  have hm : 0 < m := Real.exp_pos _
  have full : V.width.value (R.clock (U.selected (Q.clock (Q.selected a)))) =
      m * |Y₀.factor (packetOrdinaryInput x)| := by
    refine (U.observed _).symm.trans ?_
    change |U.values (Q.clock (Q.selected a))| = _
    rw [Y₀.exact, mul_left_comm, abs_mul, abs_of_pos hm]
    rfl
  change U.unitValue Y₀ / |Y₀.factor (packetOrdinaryInput x)| = m / (_ / U.unitValue Y₀)
  rw [full, div_div_eq_mul_div, mul_div_mul_left _ _ hm.ne']

/-- The extra physical degree may be an ordinary or a free
coordinate. The width used for the inverse differs from the original
numerical width by a fixed positive scalar.
Source: `05-elimination.tex:103–135,354–400,818–834`. -/
def independent (uncut : E.NoCut) (prior : ScheduledRebasedStart Q.extension Q.result)
    {ξ : Fin (Q.result.n+Q.result.k)} (h : Q.Replacement ξ)
    (J : ScheduledCalibratedInput Q.result (Q.paired.slot (R.paired.slot V.widthSlot))
      Q.actualExponent Y₀.factor) : R.Independent (U.scaled Y₀) where
  selected := U.selected
  strict := U.strict
  change := U.change
  index := U.index
  clock := U.clock
  reference := R.target
  points := U.points
  projected := R.project_target
  discrepancy := by
    refine Eventually.of_forall fun a => ?_
    have hp : 0 < U.scaled Y₀ a := div_pos (V.width.positive _) (U.positive Y₀)
    rw [dist_self]
    exact ⟨hp, mul_nonneg (by norm_num) hp.le⟩
  input := Q.result
  paired := Q.paired
  sub := Q.clock ∘ Q.selected
  compare := Q.paired.LeadingComparison
  same := Q.history.1
  pass := Q.history.2.1
  chronological := Q.history
  samples := Q.samples
  old := E.chain.earlier_uncut uncut R.position R.member
  refined := Q.history.noCut U.uncut
  width := Q.actualExponent
  factor := Y₀.factor
  prepared := J
  parameter := ξ
  direct := Y₀.direct J h U.uncut R.transverse prior
  limit := U.limit Y₀

end PromotionReference

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
