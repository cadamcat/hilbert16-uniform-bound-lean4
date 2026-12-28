import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Signed arrays and physical hits at an eligible scheduled retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free)
  (selected : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free)
  (scheduled : ScheduledPreparedRecorded selected.field.core (fun _ : Fin 1 => selected.field.core))

private abbrev scheduledInitial := (records.start uniform positive recorded).endpoint

private abbrev scheduledTestedStart :=
  (ScheduledPreparedChain.startRetested (source := recipe.certificate uniform) (.ofTest eligible selected)
    scheduled).endpoint

private theorem scheduled_common_of_domain {source : RootCertificate P A} {U V : ScheduledPreparedEndpoint source}
    (R : ScheduledPreparedRetention U V)
    (domain : ∀ x ∈ (V.slots 0).core.realDomain, R.AtPoint x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (V.field.ordinaryInput x) V.b < r →
        dist (V.field.freeInput x) (V.field.freeInput (V.anchors.point a)) < ε → R.AtPoint x := by
  let C := (V.slots 0).core
  obtain ⟨r, hr, ordinary⟩ := Metric.mem_nhds_iff.mp
    (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)
  refine ⟨r, hr, Eventually.of_forall fun a => ?_⟩
  obtain ⟨ε, hε, freeRoom⟩ := Metric.mem_nhds_iff.mp
    (C.freeDomain_open.mem_nhds ((C.real_domain_product _).mp (V.anchors.admissible a)).2)
  exact ⟨ε, hε, fun x ord freeNear => domain x
    ((C.real_domain_product x).mpr ⟨ordinary (mem_ball.mpr ord), freeRoom (mem_ball.mpr freeNear)⟩)⟩

/-- The native selected test determines both the retested initial
field and the retained names of its original inputs. Source:
`04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
def scheduledSelectedRootRetention :
    ScheduledPreparedRetention (scheduledInitial records uniform positive recorded)
      (scheduledTestedStart (recipe := recipe) uniform S free eligible selected scheduled) where
  node := S.oldNode
  free := free
  ordinary := S.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := prepared_retest_ordinary_limit S
  original _ := rfl
  originalFree _ := rfl
  freeNode := eligible.1
  dependent := S.old_dependent
  coefficients := S.old_coefficient
  unused := S.no_new_old_terms

/-- Start the synchronized replay at the native prepared test. Its
actual old hits, field and retained arrays use that single selected
test. Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–269`. -/
theorem scheduledSelectedRootRetention_chronological :
    (scheduledSelectedRootRetention records uniform positive recorded S free eligible selected scheduled).Chronological
      selected.anchorMap.subsequence := by
  refine ⟨⟨selected.anchorMap.strictMono, Eventually.of_forall selected.anchorMap.exact_hit,
    Eventually.of_forall (fun _ => rfl), ?_, fun _ => ?_⟩,
    ⟨eligible.2.2.1, eligible.2.2.2.1⟩, 0, Nat.zero_le _,
    fun h => (Nat.zero_ne_one h).elim, List.Forall₂.nil⟩
  · apply scheduled_common_of_domain
    intro x hx
    exact ⟨hx, selected.anchorMap.admissible x hx, rfl,
      selected.anchorMap.current_scale x hx, fun _ => selected.anchorMap.actual_pullback x hx⟩
  · exact prepared_retest_terminal_germs S _ _ selected.tested.2.2.property.2.2.2.1.1

#print axioms scheduledSelectedRootRetention_chronological

/-- The selected native root test also retains both signed arrays in
every original dependent background. This is the background comparison
used when the first paired regular solve is reached.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
theorem scheduledSelectedRootRetention_backgrounds :
    (scheduledSelectedRootRetention records uniform positive recorded S free eligible selected scheduled).BackgroundArrays := by
  intro i _
  exact prepared_retest_terminal_germs S _ _ (selected.tested.2.2.property.2.2.2.2.1 i)

#print axioms scheduledSelectedRootRetention_backgrounds

/-- The selected test for an eligible saturation supplies one comparison
of the scalar and all original dependent backgrounds. Both readings use
the same physical projection and offset.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:233–269`. -/
theorem ScheduledRootRecords.retainedStart :
    ∃ (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free)
      (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
      let retain := scheduledSelectedRootRetention records uniform positive recorded S free eligible test served
      retain.Chronological test.anchorMap.subsequence ∧ retain.BackgroundArrays := by
  obtain ⟨test, served⟩ := records.retested S free positive eligible
  exact ⟨test, served,
    scheduledSelectedRootRetention_chronological records uniform positive recorded S free eligible test served,
    scheduledSelectedRootRetention_backgrounds records uniform positive recorded S free eligible test served⟩

#print axioms ScheduledRootRecords.retainedStart

end Hilbert16.CleanRoom.Route
