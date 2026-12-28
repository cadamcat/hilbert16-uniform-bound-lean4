import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPendingBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedField
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The higher pending center at a prescribed numerical floor -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Terminal.Parent

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} (S : T₀.Parent Q β)

set_option maxHeartbeats 3700000 in
/-- The active terminal and its earlier reference precede
realization. After realization a higher pending center requests
the field power and the lower inverse price. Only then is the
accuracy of the carried records and their derivatives requested.
Source: `05-elimination.tex:636–673,870–898,936–968,984–1028`. -/
theorem deferred (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (old : H.endpoint.NoCut) (degree : n+1 ≤ n') (size : n+1+k = n'+k')
    {q₀ N₀ c : ℕ} (Y₀ : Rows V' q₀) (ready : Q.Ready Y₀ (V'.width.value ∘ Q.clock) N₀)
    (low : ∀ᶠ j in atTop, V'.width.value (Q.clock j) ^ c ≤ monomialValue H.endpoint.field β (B.point j))
    (small : ∀ᶠ x in H.endpoint.sourceFilter, |Q.centerSum x| ≤ |(Y i).value x|)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (lower : T₀.Deferred) : S.terminal.Deferred := by
  intro D I aligned μ pos same M k₁
  obtain ⟨K, prior⟩ := occurrence (S.lower D)
  obtain ⟨L⟩ := S.location I K laws.formation aligned prior
  obtain ⟨ν, positive, coords⟩ := Records.choose_exponent K
  have eq : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates K.position.before.m ν) :=
    same.trans coords.symm
  obtain ⟨N, solve⟩ := lower (S.lower D) K prior ν positive coords ((M+1)*(2*l)) (max k₁ 2)
  let loss := (2*(M+1))*(4*(2*N)+1)
  refine ⟨loss + 2*N₀, ?_⟩
  intro a
  obtain ⟨Y₂⟩ := solve ((a+p+1)+loss)
  let R := Y₂.past
  let J := Y₂.records
  obtain ⟨Z⟩ := L.trace J laws.formation
  obtain ⟨W, matching⟩ := J.matched_width laws.formation Y₂.uncut positive coords
    (by omega : 1 ≤ (a+p+1)+loss) Y₂.accuracy
  obtain ⟨F₁⟩ := W.fit M laws.formation Y₂.graph Y₂.uncut Y₂.family S.high hl S.small
  obtain ⟨O⟩ := F₁.open_graph laws
  have current := all O.retest.start _ rfl O.retest.graph (O.retest.history.noCut F₁.uncut)
  obtain ⟨A₀⟩ := O.prepare laws current F₁.uncut R.transverse F₁.positive
  let U := F₁.independent O A₀ Y₂.uncut
  have one : U.input.n + U.input.k = R.position.before.n + R.position.before.k + 1 := by
    have count : U.input.n = 1 + R.position.before.n := O.size
    have free : U.input.k = R.position.before.k := O.inputs
    omega
  have parameter : U.parameter ∉ Set.range U.paired.position := O.fresh_direction
  obtain ⟨G⟩ := U.paired_inputs Z.prior O.retest.graph one parameter
  obtain ⟨X⟩ := ScheduledParameterRows.exists_rows (E := Y₂.result) J.active Y₂.count
  have den := W.denominators M hl Y₂.uncut Y₂.charges
  have bound := W.conditioned M Y₂.rows X hl Y₂.inverse
  have orderPos : 1 ≤ p := S.high.le
  obtain ⟨A₁⟩ := F₁.realize O A₀ laws old Y₂.graph Y₂.uncut S.high (W.strict M hl) hl
    den (R.parameterSquare Y₂.rows X) (R.covers_parameter Y₂.rows X) bound p ((a+p+1)+loss+N) orderPos
  obtain ⟨T₁⟩ := Z.select_return G A₁
  have raised : U.width = raiseExponent U.paired.node (scheduledWidthExponent F₁.node (W.exponent M) l) := rfl
  have flat := W.flat M Y₂.uncut hl Y₂.flat F₁
  have cap := A₁.pending_bound laws.formation old S.high (by omega) multiple hl an coeff top
    F₁.positive raised flat
  have zero := T₁.flat laws.formation old small pos eq raised (W.previous M hl matching F₁) cap
  exact T₁.answer laws all old Y₂.uncut degree size Y₂.degree Y₂.size one (F₁.front O A₀ Y₂.uncut)
    rfl parameter orderPos Y₀ ready low (W.scaled M hl S.small U) zero Y₂.inverse
    (a := a) rfl Y₂.accuracy Y₂.derivative k₁

end Terminal.Parent
#print axioms Terminal.Parent.deferred

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
