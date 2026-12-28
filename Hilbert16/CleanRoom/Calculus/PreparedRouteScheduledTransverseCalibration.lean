import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExplicitCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseArgument
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Calibrating the independent Taylor coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

/-- An exposed ordinary variable, with the original width and
ordinary factor evaluated at the same selected physical samples.
Source: `05-elimination.tex:233–245,264–281,345–378,387–400`. -/
structure ScheduledCalibratedInput (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d+1)) (ν : FlagExponent D.m) (r : Space D.n → ℝ) where
  result : ScheduledPreparedEndpoint source
  openInput : ScheduledTransverseInput D result w 0
  index : result.chain.index = D.chain.index ∘ openInput.clock
  through : D.chain.Through → result.chain.Through
  fixed : D.chain.FixedFreeAlong id → result.chain.FixedFreeAlong id
  count : result.k = D.k
  scale : result.m = D.m
  points : ∀ a, openInput.input (result.anchors.point a) = D.anchors.point (openInput.clock a)
  scales : ∀ a i, result.field.scale (result.anchors.point a) (openInput.node i) =
    D.field.scale (D.anchors.point (openInput.clock a)) i
  positive : 0 < raiseExponent openInput.node ν
  form : ScheduledRatio (fun x : Space result.n => r (x ∘ openInput.indexEquiv))
  calibrated : ∀ a, scheduledSamples result (openInput.slot w) a =
    r (packetOrdinaryInput (result.anchors.point a) ∘ openInput.indexEquiv) *
      result.field.monomial (raiseExponent openInput.node ν) (result.anchors.point a)
  history : ∃ (middle : ScheduledPreparedEndpoint source) (p : ScheduledPreparedRetention D middle)
      (t : ℕ → ℕ) (f : Space (result.n+result.k) → Space (middle.n+middle.k))
      (s : ℕ → ℕ) (hs : StrictMono s),
    p.Chronological t (fun _ _ h => h.LeadingComparison) ∧ p.ExactSamples t ∧
    PlainExtension middle result f s hs ∧ openInput.input = p.project ∘ f ∧
    Tendsto f result.sourceFilter middle.sourceFilter ∧
    (∀ᶠ x in result.sourceFilter, ContinuousAt f x) ∧ openInput.clock = t ∘ s ∧ middle.m = result.m ∧
    (∀ i, (openInput.node i).val = (p.node i).val) ∧
    (∀ᶠ x in result.sourceFilter, DifferentiableAt ℝ f x) ∧
    middle.n+middle.k = D.n+D.k+1 ∧
    ∃ ξ, ξ ∉ range p.position ∧
      ∀ x ∈ result.field.core.realDomain, f x ξ = x (Fin.castAdd result.k openInput.axis)
  current : ∃ (S : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors)),
    ScheduledRebasedStart S result

/-- The factor on either graph is bounded at the base. Open the
transverse argument at the observed value, retaining exact calibration
on the new chart before preparing the Taylor polynomials.
Source: `05-elimination.tex:233–245,254–281,345–378,387–400`. -/
theorem ScheduledCurrentRetest.calibrate_input (current : ScheduledCurrentRetest D)
    (laws : ScheduledPreparedRouteLaws source) (uncut : D.NoCut)
    (w : Fin (D.d+1)) (transverse : ScheduledTransverse D w)
    {ν : FlagExponent D.m} (positive : 0 < ν)
    {r : Space D.n → ℝ} (form : ScheduledRatio r)
    (independent : ∀ x y, (∀ i : Fin D.n, i.val + 1 < D.n → x i = y i) → r x = r y)
    (old : ∀ a, scheduledSamples D w a = r (packetOrdinaryInput (D.anchors.point a)) *
      D.field.monomial ν (D.anchors.point a)) :
    Nonempty (ScheduledCalibratedInput D w ν r) := by
  have samples : D.NearSamples id D.anchors.point :=
    fun ε pos => Eventually.of_forall fun _ => ⟨mem_ball_self pos, fun _ => rfl⟩
  have pos : 0 < exponentOfCoordinates D.m (exponentCoordinates D.m ν) := by
    rwa [exponentOfCoordinates_coordinates]
  have small := (uncut.monomial_zero pos).comp (samples.tendsto_source strictMono_id)
  have limit : Tendsto (scheduledSamples D w) atTop (𝓝 0) := by
    have result := ((form.continuous.tendsto D.b).comp D.anchors.ordinary_converges).mul small
    rw [mul_zero] at result
    exact result.congr fun a => (old a).symm
  obtain ⟨U⟩ := current.open_coordinate laws w transverse limit
  obtain ⟨J, R, clock, idx, init, hit, fixed, points, slot, count, scale, ⟨f, plain, map, tendsto, cont, nodes, smooth, axis⟩, scales⟩ := U.argument uncut
  have strict := raiseExponent_strictMono R.node positive
  change raiseExponentAdd R.node 0 < _ at strict
  rw [map_zero] at strict
  refine ⟨⟨J, R, idx, hit, fixed, count, scale, points, scales, strict, form.relabel R.indexEquiv,
    R.calibrated independent old points slot scales, ?_, U.extension, U.prior.of_initial init⟩⟩
  refine ⟨U.retest.result, U.retest.paired, U.retest.selected, f, U.solved.chart.subsequence,
    U.solved.chart.strictMono, by
      have prior := U.retest.history
      rwa [U.clock, Function.id_comp] at prior, U.samples, plain, map, tendsto, cont, clock,
      U.count.trans scale.symm, nodes, smooth, ?_, Fin.castAdd U.retest.result.k U.axis, ?_, axis⟩
  · rw [U.size, U.inputs]
    omega
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [ScheduledPreparedRetention.position, Fin.addCases_left] at hi
      exact U.fresh ⟨i, Fin.castAdd_inj.mp hi⟩
    | right i =>
      simp only [ScheduledPreparedRetention.position, Fin.addCases_right, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd] at hi
      omega

#print axioms ScheduledCurrentRetest.calibrate_input

end Hilbert16.CleanRoom.Route
