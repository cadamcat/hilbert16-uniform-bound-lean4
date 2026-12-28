import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationBounds.TaylorAtoms
/-! # Full independent derivatives on the source neighborhood -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- Any selected positive operand has bounded jets on a common
independent neighborhood. This includes all the mixed derivatives
with respect to ordinary and free inputs.
Source: `04-calculus.tex:197–205,561–605`, `05-elimination.tex:264–281,307–332`. -/
theorem NoCut.operand_jets (uncut : D.NoCut)
    {f : Space (D.n + D.k) → ℝ} (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (pos : (read.next.fields read.slot).Positive) (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in D.sourceFilter,
      AnalyticAt ℝ f x ∧ ∀ j ≤ order, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  obtain ⟨C, hC, bound⟩ := Route.selected_positive_uniform_segment (B := D.anchors)
    (read.next.ready.1.complex read.slot) read.restriction read.value_on_result pos [] order
  refine ⟨C, hC, source_of_sequences ?_⟩
  intro s z hs near
  have inside := (near.tendsto_source hs).eventually uncut.source_inside
  have here := bound z z s (near.tracks hs) inside (Eventually.of_forall fun _ _ => rfl) (by simp)
  exact here.mono fun a h =>
    ⟨(h _ (left_mem_segment ℝ _ _)).2.1, (h _ (left_mem_segment ℝ _ _)).2.2.2⟩

/-- Setting one zero-based ordinary coordinate to zero preserves
the source filter, even when the inserted records have moved. -/
theorem center_inputs (axis : Fin D.n) (center : D.b axis = 0) :
    Tendsto (transverseCenter (Fin.castAdd D.k axis)) D.sourceFilter D.sourceFilter := by
  let ξ := Fin.castAdd D.k axis
  refine tendsto_def.mpr fun U hU => source_of_sequences (D := D) ?_
  intro s z hs near
  let y := transverseCenter ξ ∘ z
  have close : Tendsto (fun a => dist (y a) (z a)) atTop (𝓝 0) := by
    have conv := tendsto_pi_nhds.mp (D.source_ordinary.comp (near.tendsto_source hs)) axis
    rw [center] at conv
    have small := conv.abs
    rw [abs_zero] at small
    refine small.congr fun a => ?_
    change |z a ξ| = dist (transverseCenter ξ (z a)) (z a)
    rw [dist_comm, Hilbert16.EliminationBounds.dist_transverseCenter]
  have fixed (a : ℕ) (j : Fin k) : y a (Fin.natAdd D.n (D.oldFree j)) =
      z a (Fin.natAdd D.n (D.oldFree j)) := by
    have ne : Fin.natAdd D.n (D.oldFree j) ≠ ξ := by
      simp only [ξ, Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    exact Function.update_of_ne ne _ _
  exact ((near.displaced close (Eventually.of_forall fixed)).tendsto_source hs).eventually hU

#print axioms NoCut.operand_jets
#print axioms center_inputs

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
