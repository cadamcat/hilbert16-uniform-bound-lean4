import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedChartMarkedRecut
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledProductPlans
import Hilbert16.CleanRoom.Calculus.ScheduledProductSources
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledUniformRecut
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
/-! # The chart induction on smaller products

Keep the same occurrences, marks and order of coherence. Restrict
the earlier datum to the smaller product and use its selected paths
for the initial answers and every finite marked calculation.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`,
`04-calculus.tex:34–77,223–241,623–652,663–694,795–817`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}
  {U : Set (Space n)} {W : Set (Space k)}

set_option maxHeartbeats 4200000 in
theorem ScheduledSourcedChart.recut (H : ScheduledSourcedChart V near order L)
    (context : Inside C U W) (inside : ∀ e, Inside (L e).core U W) (nonempty : W.Nonempty)
    (regime : PacketRegimeWitness (Hilbert16.CleanRoom.recut C U W context))
    (close : UsesPaidContinuations (Hilbert16.CleanRoom.recut C U W context))
    (operands : DerivativeRule.PreparedOperands (Hilbert16.CleanRoom.recut C U W context)) :
    Nonempty (ScheduledSourcedChart (V.recut context) near order
      (fun e => recutAtom (L e) context (inside e))) := by
  let D := productOfInside context nonempty
  have law := H.law.recut context inside nonempty
  obtain ⟨e, head⟩ := H.head
  apply scheduledChart_of_paid (ctx := D.restrictedData H.context regime)
    close operands law (fun _ => Subset.rfl) ⟨e, recut_congr head (inside e)⟩
    (PreparedListAnswerData.productCarrier context nonempty regime H.carrier) H.context_order
    (H.receipts.on_product D regime) (H.retained.on_product D regime) H.context_rate
    (H.context_classes.on_product D regime) (product_plan_inputs D regime H.context_inputs) H.shape
    (H.answers.recut context inside nonempty) (H.short.recut context inside nonempty)
    (H.floors.recut context inside nonempty)
  · exact fun i => (H.sources i).recut context inside nonempty regime
  · exact fun i => PreparedListAnswerData.joinlessSources_recut context inside nonempty regime (H.joinless i)

theorem ScheduledSourcedOn.recut (stored : ScheduledSourcedOn V near order X)
    (context : Inside C U W) (inside : ∀ e, Inside (X e) U W) (nonempty : W.Nonempty)
    (regime : PacketRegimeWitness (Hilbert16.CleanRoom.recut C U W context))
    (close : UsesPaidContinuations (Hilbert16.CleanRoom.recut C U W context))
    (operands : DerivativeRule.PreparedOperands (Hilbert16.CleanRoom.recut C U W context)) :
    ScheduledSourcedOn (V.recut context) near order
      (fun e => Hilbert16.CleanRoom.recut (X e) U W (inside e)) := by
  obtain ⟨count, members, index, same, ⟨H⟩⟩ := stored
  have fits (e : Fin count) : Inside (members e).core U W :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (H.covers e)⟩
  exact ⟨count, fun i => recutAtom (members i) context (fits i), index,
    fun i => recut_congr (same i) (fits (index i)), H.recut context fits nonempty regime close operands⟩

#print axioms ScheduledSourcedChart.recut
#print axioms ScheduledSourcedOn.recut

end Hilbert16.CleanRoom.Route

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {U : Set (Space n)} {W : Set (Space k)}

theorem ScheduledSourcedOn.narrow (stored : ScheduledSourcedOn V near order (fun i => (Y i).core))
    (ready : ScheduledPreparedRawReady Y) (cut : PreparedCut Y B U W)
    (close : UsesPaidContinuations (cut.scheduledSlots ready 0).core)
    (operands : DerivativeRule.PreparedOperands (cut.scheduledSlots ready 0).core) :
    ScheduledSourcedOn (V.recut (cut.inside 0)) near order (fun i => (cut.scheduledSlots ready i).core) :=
  stored.recut (cut.inside 0) cut.inside ⟨_, (cut.points 0).2⟩ cut.regime close operands

#print axioms ScheduledSourcedOn.narrow

end Hilbert16.CleanRoom.Route
