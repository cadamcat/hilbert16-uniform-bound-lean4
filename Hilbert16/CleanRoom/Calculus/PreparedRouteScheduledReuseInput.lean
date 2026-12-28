import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledIdentityHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # Calibration with the already inserted parameter -/

set_option autoImplicit false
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


open private fresh_before_last from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth
open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
open private ScheduledPreparedRetention.identity_exponent from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity

variable {η : Fin (R.position.before.n+R.position.before.k)}

theorem parameter_constant (Z : R.position.before.Correction) (old : R.position.before.NoCut)
    (fresh : η ∉ range R.paired.position) :
    ∀ᶠ x in Z.result.sourceFilter,
      fderiv ℝ (Z.result.slots (R.paired.slot V.widthSlot)).value x (Pi.single η 1) = 0 := by
  filter_upwards [(ScheduledComparedLift.before Z old).eventually R.readings] with x reads
  have domain := (C.center.ambient.endpoint.chain.rawReady.2.2.2 V.widthSlot).symm.subset
    reads.self_of_nhds.original
  exact R.paired.fresh_partial fresh
    ((C.center.ambient.endpoint.slots V.widthSlot).analytic _ domain).differentiableAt
    (reads.mono fun _ h => h.value V.widthSlot)

set_option maxHeartbeats 1500000 in
/-- The extra direction belongs to the lower product already.
Use the identity comparison and open only the transverse argument.
Source: `05-elimination.tex:233–245,345–378,836–861`. -/
theorem reuse (laws : ScheduledPreparedRouteLaws source) (ok : E.NoCut)
    (graph : E.GraphRecipe) (family : ScheduledRetestFamily E)
    {ρ : ℕ → ℝ} {ref : ℕ → Space (R.position.before.n+R.position.before.k)}
    (project : ∀ a, R.paired.project (ref a) = V.ambient.endpoint.anchors.point (R.clock a))
    (near : ∀ᶠ a in atTop, 0 < ρ a ∧ dist (R.target a) (ref a) ≤ 1/2 * ρ a)
    {s : ℕ → ℕ} (hs : StrictMono s) (Z : R.position.before.Correction)
    (index : Z.index = R.position.index ∘ s) (points : ∀ a, Z.result.anchors.point a = ref (s a))
    (fresh : η ∉ range R.paired.position)
    {μ : FlagExponent R.position.before.m} (positive : 0 < μ)
    {r : Space R.position.before.n → ℝ} (form : ScheduledRatio r) (nonzero : ∀ x, r x ≠ 0)
    (indep : ∀ x y, (∀ i : Fin R.position.before.n, i.val + 1 < R.position.before.n → x i = y i) → r x = r y)
    (signed : ∀ a, scheduledSamples Z.result (R.paired.slot V.widthSlot) a =
      r (packetOrdinaryInput (Z.result.anchors.point a)) * Z.result.field.monomial μ (Z.result.anchors.point a))
    (ratio : Tendsto (fun a => Z.result.field.monomial μ (Z.result.anchors.point a) / ρ (s a)) atTop (𝓝 1))
    (direct : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in Z.result.sourceFilter, c * Z.result.field.monomial μ x ≤
      |fderiv ℝ (ScheduledRatio.amplitude Z.result μ r) x (Pi.single η 1)|) :
    ∃ U : R.Independent ρ, U.input.n + U.input.k = R.position.before.n + R.position.before.k ∧
      U.prepared.ratio U.prepared.result.b ≠ 0 ∧ U.width = raiseExponent U.paired.node μ ∧
      U.parameter = U.paired.position η ∧ U.reference = ref := by
  have old := E.chain.earlier_uncut ok R.position R.member
  have good := Z.uncut old
  obtain ⟨_, _, _, _, init, previous⟩ := E.chain.suffix_map _ R.member
  have current := family _ (Z.initial.trans init) (Z.graph (previous graph)) good
  obtain ⟨J⟩ := current.calibrate_input laws good (R.paired.slot V.widthSlot) R.transverse
    positive form indep signed
  have other : ∀ i : Fin Z.result.n, i.val + 1 = Z.result.n → Fin.castAdd Z.result.k i ≠ η :=
    fresh_before_last _ R.passive (ScheduledTransverse.of_regular C.center.ambient C.center.regular) fresh
  obtain ⟨c, pos, bound⟩ := direct
  have slope := J.direct_lower good R.transverse form indep η other (R.parameter_constant Z old fresh) bound
  have clock : Z.result.chain.index = E.chain.index ∘ s := by
    rw [Z.clock, index, E.chain.path_index _ R.member]
    rfl
  have prior := Hilbert16.CleanRoom.ScheduledPreparedRetention.identity_history Z.result laws.formation
  let U : R.Independent ρ :=
    ⟨s, hs, Z, index, clock, ref, points, project, near, Z.result, Hilbert16.CleanRoom.ScheduledPreparedRetention.identity Z.result, id,
      (Hilbert16.CleanRoom.ScheduledPreparedRetention.identity Z.result).arrays, Hilbert16.CleanRoom.ScheduledPreparedRetention.identity_sameStage _, Hilbert16.CleanRoom.ScheduledPreparedRetention.identity_passive _, prior,
      Hilbert16.CleanRoom.ScheduledPreparedRetention.identity_samples _, old, good, μ, r, J, η, ⟨c, pos, slope⟩, ratio⟩
  refine ⟨U, rfl, nonzero _, (ScheduledPreparedRetention.identity_exponent Z.result μ).symm, ?_, rfl⟩
  change η = (Hilbert16.CleanRoom.ScheduledPreparedRetention.identity R.position.before).position η
  induction η using Fin.addCases <;> simp only [ScheduledPreparedRetention.position, Fin.addCases_left, Fin.addCases_right] <;> rfl

#print axioms parameter_constant
#print axioms reuse

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
