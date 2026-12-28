import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInitialRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysicalColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseControl
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Control of the complete variation at the earlier chart -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

private theorem project_frozen {E D : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention E D)
    {v : Space (D.n+D.k)} (frozen : ScheduledFrozen D v) :
    ScheduledFrozen E (coordinateSelector g.position v) := by
  intro j
  change v (g.position (Fin.natAdd E.n (E.oldFree j))) = 0
  rw [ScheduledPreparedRetention.position, Fin.addCases_right, g.originalFree]
  exact frozen j

set_option maxHeartbeats 2600000 in
theorem initial_column (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut)
    (orderPos : 1 ≤ order) {σ : ℕ → ℝ} (small : Tendsto σ atTop (𝓝 0))
    (major : ∀ᶠ a in atTop, ρ a ≤ 2 * σ a)
    {B a : ℕ} (depth : t = a+B)
    (bound : R.WithParameter S ξ σ B)
    {η : Fin (R.position.before.n+R.position.before.k)} (fresh : η ∉ range R.paired.position)
    (response : R.Response S ξ (Pi.single η 1) σ a)
    (exposed : ∀ᶠ j in atTop,
      ‖fderiv ℝ (U.exposed ∘ J.replay.complete.map) (J.correction.result.anchors.point j)
        (J.initialDirection j)‖ ≤ σ (J.selected j) ^ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      let x : Space (J.replay.result.n+J.replay.result.k) := J.correction.result.anchors.point j
      let v := J.initialDirection j
      ‖fderiv ℝ J.replay.physical x v - Pi.single η 1‖ ≤ K * σ (J.selected j) ^ a ∧
      ScheduledFrozen H.endpoint (fderiv ℝ J.physicalMap x v) ∧
      ‖fderiv ℝ J.physicalMap x v‖ ≤ K * σ (J.selected j) ^ a := by
  obtain ⟨K, hK, rows⟩ := J.initial_rows formation ok orderPos small major depth bound _ response
  obtain ⟨L, hL, control⟩ := R.transverse.derivative_control U.old
  have move := J.replay.physical_source.tendsto_source (U.argument.strict.comp J.replay.strict)
  have past := move.comp J.tends_replay
  let M := max 1 K
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  refine ⟨L*M, mul_pos hL hM, ?_⟩
  filter_upwards [rows, exposed, past.eventually R.readings, past.eventually control,
    J.tends_replay.eventually (Coordinates.physical_column J.replay R.member),
    J.tends_replay.eventually (Coordinates.tangent_eq (R := J.replay)),
    J.tends_replay.eventually (Coordinates.back_derivative (R := J.replay) R.paired),
    J.tends_replay.eventually J.replay.pair.uncut.source_inside,
    J.strict.tendsto_atTop.eventually major, J.strict.tendsto_atTop.eventually U.discrepancy]
    with j lower smallAxis read cap on h g hx high pos
  let x : Space (J.replay.result.n+J.replay.result.k) := J.correction.result.anchors.point j
  let v := J.initialDirection j
  let d := fderiv ℝ J.replay.physical x v
  let z : Space (R.position.before.n+R.position.before.k) := Pi.single η 1
  let w := σ (J.selected j) ^ a
  have hw : 0 < w := pow_pos (by linarith only [pos.1, high]) _
  have stationary : fderiv ℝ (R.position.before.slots (R.paired.slot V.widthSlot)).value
      (J.replay.physical x) z = 0 := by
    have inside := (V.ambient.endpoint.chain.rawReady.2.2.2 V.widthSlot).symm.subset read.self_of_nhds.original
    exact R.paired.fresh_partial fresh ((V.ambient.endpoint.slots V.widthSlot).analytic _ inside).differentiableAt
      (read.mono fun _ e => e.value V.widthSlot)
  have estimate : ‖d-z‖ ≤ L*M*w := by
    rw [mul_assoc]
    refine cap _ _ (mul_pos hM hw) ?_ ?_
    · change |fderiv ℝ (R.position.before.slots (R.paired.slot V.widthSlot)).value
        (J.replay.physical x) (d-z)| ≤ M * w
      have axis : fderiv ℝ (R.position.before.slots (R.paired.slot V.widthSlot)).value
          (J.replay.physical x) d = fderiv ℝ J.replay.complete.map x v
            (Fin.castAdd U.prepared.result.k U.argument.axis) := (on v).2.1
      rw [map_sub, stationary, sub_zero, axis, ← Real.norm_eq_abs]
      let A : Space (U.prepared.result.n+U.prepared.result.k) →L[ℝ] ℝ :=
        .proj (Fin.castAdd U.prepared.result.k U.argument.axis)
      have eq := (A.hasFDerivAt.comp x
        (J.replay.complete.analytic x hx).differentiableAt.hasFDerivAt).fderiv
      change ‖fderiv ℝ (A ∘ J.replay.complete.map) x v‖ ≤ w at smallAxis
      rw [eq] at smallAxis
      exact smallAxis.trans (le_mul_of_one_le_left hw.le (le_max_left _ _))
    · intro i hi
      rw [Pi.sub_apply, ← Real.norm_eq_abs]
      exact (lower i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)
  refine ⟨estimate, ?_⟩
  have proj : fderiv ℝ J.physicalMap x v = coordinateSelector R.paired.position d := by
    let L₁ : Space (R.position.before.n+R.position.before.k) →L[ℝ]
        Space (C.center.ambient.endpoint.n+C.center.ambient.endpoint.k) := coordinateSelector R.paired.position
    have left : fderiv ℝ J.physicalMap x = L₁.comp (Coordinates.tangent J.replay x) := g.2
    have right : fderiv ℝ J.replay.physical x = Coordinates.tangent J.replay x := h.2
    exact (DFunLike.congr_fun left v).trans (congrArg L₁ (DFunLike.congr_fun right.symm v))
  change ScheduledFrozen H.endpoint (fderiv ℝ J.physicalMap x v) ∧
    ‖fderiv ℝ J.physicalMap x v‖ ≤ L*M*w
  rw [proj]
  constructor
  · exact project_frozen R.paired ((on v).2.2 (J.initial_frozen j))
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans estimate)).mpr fun i => ?_
    have eq : z (R.paired.position i) = 0 :=
      Pi.single_eq_of_ne (show R.paired.position i ≠ η from fun e => fresh ⟨i, e⟩) _
    have bound := (norm_le_pi_norm (d-z) (R.paired.position i)).trans estimate
    rw [Pi.sub_apply, eq, sub_zero] at bound
    exact bound


end Independent.Realized

#print axioms Independent.Realized.initial_column

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
