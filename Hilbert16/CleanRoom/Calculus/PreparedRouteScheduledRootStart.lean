import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveRootTest
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.TestLaws
/-! # The recorded initial and retested roots of a finite history -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A}

namespace ScheduledRootRecords

/-- The selected initial singleton starts the history of the same
recipe with all its original free coordinates.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:618–625`. -/
def start (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core)
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
    ScheduledPreparedChain (recipe.certificate uniform) (OrderIso.refl (Fin k)).toOrderEmbedding
      (d := 0) (fun _ : Fin 1 => prepareUniform P uniform.uniform) A :=
  .start (.initial positive record) rfl records.initial

/-- At every eligible saturation the chain starts on the field of
the selected test, with that test's own anchors.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:233–262`. -/
theorem atSaturation (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core)
    (positive : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A))
    (free : Fin k ↪o Fin S.freeCount) (eligible : FloorPlan.eligible S free) :
    ∃ test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free,
      ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core) ∧
      Nonempty (ScheduledPreparedChain (recipe.certificate uniform) free (d := 0)
        (fun _ => test.field) test.regime) := by
  obtain ⟨test, scheduled⟩ := records.retested S free positive eligible
  exact ⟨test, scheduled, ⟨.startRetested (.ofTest eligible test) scheduled⟩⟩

/-- The scheduled record belongs to the actual test with its recorded
offset, so the passive inputs and the old physical inputs have one
common clock. Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:256–262`. -/
theorem leadingPassive (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core)
    (positive : P.Positive) (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q)
    (small : Tendsto x atTop (𝓝 0)) :
    let O := packetOrdinaryFlag P.core A
    let S := preparedLeadingPassiveSaturation O A.flag_saturated s grows x small
    let free := (OrderIso.refl (Fin k)).toOrderEmbedding
    ∃ test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free,
      Nonempty (ScheduledPreparedChain (recipe.certificate uniform) free (d := 0) (fun _ => test.field) test.regime) ∧
      (∀ a, test.anchorMap.map (test.regime.point a) = A.point (s (a + test.offset))) ∧
      ∀ a i, test.regime.point a (Fin.castAdd k (Fin.castAdd n i)) = x (a + test.offset) i := by
  intro O S free
  have eligible := preparedLeadingPassiveSaturation_eligible O A.flag_saturated s grows x small
  obtain ⟨test, _, chain⟩ := records.atSaturation uniform positive S free eligible
  refine ⟨test, chain, test.hit, fun a i => ?_⟩
  rw [test.point_eq a]
  let a' := a + test.offset
  change Fin.append (Fin.append (x a') (O.ordinary (s a')))
    (fun j : Fin k => O.sequence.scale (s a') (F.freeNode j)) (Fin.castAdd k (Fin.castAdd n i)) = x a' i
  rw [Fin.append_left, Fin.append_left]

#print axioms start
#print axioms atSaturation
#print axioms leadingPassive

end ScheduledRootRecords
end Hilbert16.CleanRoom.Route

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {RootTag : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Tag : Type} {n d : ℕ} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each step keeps the scheduled record of its actual slots.
Changing the reference sequence alone preserves the entire list.
Source: `04-calculus.tex:185–241,1068–1144`. -/
theorem recorded (history : ScheduledPreparedChain source free Y B) :
    ScheduledPreparedRecorded (Y 0).core (fun i => (Y i).core) := by
  induction history with
  | start _ _ scheduled => exact scheduled
  | startRetested _ scheduled => exact scheduled
  | absorb _ _ _ read _ _ => exact read.stored_rawReady.1
  | move _ _ step _ => exact step.prepared
  | narrow _ _ _ prepared cut _ => exact (cut.scheduledRawReady prepared).1
  | implicit _ _ _ _ step _ => exact step.prepared.1
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

theorem rawReady (history : ScheduledPreparedChain source free Y B) :
    ScheduledPreparedRawReady Y :=
  ⟨history.recorded, history.solverReady.2.1 0, history.solverReady.2.2⟩

#print axioms recorded
#print axioms rawReady

end Hilbert16.CleanRoom.ScheduledPreparedChain
