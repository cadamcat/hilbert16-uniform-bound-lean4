import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionInitialHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Calibration of a promoted coordinate on a scheduled graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace ScheduledPromotionReplay

variable {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- The strict width at actual samples with no coefficient in
the retained ordinary variables. The single bounded degree is
kept even when the sampled logarithmic remainder vanishes.
Source: `05-elimination.tex:103–118,138–155`. -/
structure Calibrated where
  weights : Space R.result.n
  zero : ∀ i, weights (R.paired.ordinary i) = 0
  form : (Function.Surjective R.extension.oldNode ∧
        ∃ j, j ∉ range R.paired.ordinary ∧ weights = Pi.single j 1) ∨
        (¬ Function.Surjective R.extension.oldNode ∧ weights = 0)
  exact : ∀ a, w (R.clock (R.selected a)) = lateralSign R.sign *
    (R.result.field.monomial R.actualExponent (R.result.anchors.point a) *
      Real.exp (-(R.constant + ∑ j, weights j * packetOrdinaryInput (R.result.anchors.point a) j)))

variable {R} in
theorem Calibrated.slot (U : R.Calibrated) (i : Fin (E.d + 1))
    (old : ∀ a, (E.slots i).value (E.anchors.point a) = w a) (a : ℕ) :
    (R.result.slots (R.paired.slot i)).value (R.result.anchors.point a) = lateralSign R.sign *
      (R.result.field.monomial R.actualExponent (R.result.anchors.point a) *
        Real.exp (-(R.constant + ∑ j, U.weights j * packetOrdinaryInput (R.result.anchors.point a) j))) :=
  (R.samples.scalar a i).trans ((old _).trans (U.exact a))

theorem calibrated (old : R.RetainedScales) (dep : R.FirstDependent) :
    Nonempty R.Calibrated := by
  obtain ⟨weights, zero, eq, form⟩ := R.signed_monomial old dep
  exact ⟨⟨weights, zero, form, eq⟩⟩

#print axioms Calibrated.slot
#print axioms calibrated

end ScheduledPromotionReplay

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Promote on the first saturation of a graph hitting the original
anchors. All scales are calibrated, including the dependent members
of the inserted chain, at the same actual selected inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239,725–729`. -/
theorem ScheduledRootRecords.calibrated_first
    (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform)
      (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive recorded).endpoint)
    (graph : H.endpoint.GraphRecipe) (hit : H.Through)
    (w : ℕ → ℝ) (zero : Tendsto w atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (R : ScheduledPromotionReplay H.endpoint (packetOrdinaryFlag P.core A) w)
      (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression R.extension R.free)
      (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
      R.result.chain.initial = scheduledRetestedStart test R.eligible served ∧
        R.extension.subsequence = H.index ∘ R.clock ∧ R.result.chain.Through ∧
        (∀ a j, R.result.field.scale (R.result.anchors.point a) (R.scaleIndex j) =
          R.extension.flag.sequence.scale (R.selected a) j) ∧ Nonempty R.Calibrated := by
  obtain ⟨R, test, served, init, clock⟩ :=
    records.first_promotion uniform positive recorded laws H start graph w zero ne
  have all := R.first_scales test init clock hit
  exact ⟨R, test, served, init, clock, R.through hit, all,
    R.calibrated (R.retainedScales_first hit clock) (fun a j _ _ _ => all a j)⟩

#print axioms ScheduledRootRecords.calibrated_first

end Hilbert16.CleanRoom.Route
