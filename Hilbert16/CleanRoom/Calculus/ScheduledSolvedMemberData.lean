import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledRegularMeasured
import Hilbert16.CleanRoom.Calculus.ScheduledOwningEntry
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeInputs
import Hilbert16.CleanRoom.Calculus.ScheduledNativeExtensions
/-! # The member data of a regular implicit graph

Use the fitted chart of the stored equations on the selected graph.
Its occurrence data supply rebases with domain inclusion for every
sufficiently large common shift. Their growth bounds are those of
the measured list and depend only on the finite growth shape.
Source: `03-separation.tex:91–112,132–147,191–205,1211–1255`,
`04-calculus.tex:34–77,223–241,795–869,927–953,1068–1105`. -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OneRateLayers.PathSupply JointGrowth JointGrowth.LaterWordsDraft Series Stage PacketFormula

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
theorem ScheduledPreparedEvaluationService.Sourced.solvedMemberData (sources : service.Sourced)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx) :
    ∃ step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B,
      (∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y B (fs i)),
        ScheduledPreparedRawLibrary (d := d) (w := s) step.graph (service.evaluate s fs valid).evaluation.fields) ∧
      ∃ (slot : ServedChart (step.cores 0)) (order : ℕ) (L : Fin (d + 1) → FrameAtom (step.cores 0))
        (near : ℕ → Set (ComplexSpace n)) (H : ScheduledSourcedChart slot near order L),
        (∀ e, (L e).core = step.cores e) ∧
        ∀ e, ComplexDatumLaw (step.cores e) ∧
          CertifiedFamilyRebaseDomains (H.datum e).uniform_forward_anchors ∧
          (H.datum e).uniform_forward_anchors.growthBound = H.growth e ∧
          ∀ R Q : PacketRequest m n k b, R.SameGrowthShape Q →
            (H.datum e).uniform_forward_anchors.growthBound R =
              (H.datum e).uniform_forward_anchors.growthBound Q := by
  obtain ⟨choice, main, lists⟩ := sources.measured usesPaidContinuations preparedOperands directWindowEvolution
    idx ready reg (contextSymbols_keepsEntry _)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, slots⟩ := main
  obtain ⟨Z, slot, order, L, same, powers, shared, pulled, _, _, _, cofinal⟩ := slots
  obtain ⟨near, ⟨H⟩⟩ := powers.full
  have record : ScheduledPreparedRecorded (Z 0) Z :=
    (congrArg (ScheduledPreparedRecorded (Z 0)) (funext same)).mp (H.recorded id powers.common)
  have laws (e) : ComplexDatumLaw (Z e) := by
    rw [← same e]
    exact (show UniformDatumLaw (L e).core from ⟨H.datum e, H.data e⟩).law
  let common := common_of_graphSlots ready.2.1 laws shared pulled
  have solvedReady := solverReady_fields _ common
  obtain ⟨clock, strict, along⟩ := regimeAt_erased B (Z 0) (cofinal B)
  refine ⟨⟨_, _, choice.sheets.graph, Z, common,
    ⟨record, solvedReady.2.1 0, solvedReady.2.2⟩, pulled, cofinal, clock, strict, along⟩,
    ?_, slot, order, L, near, H, same, fun e => ?_⟩
  · intro s fs valid
    letI : NeZero (d + 1 + s) := ⟨by omega⟩
    exact (lists s fs valid).recorded.library
  · refine ⟨laws e, (H.data e).2.2.1, H.measured e, fun R Q shape => ?_⟩
    rw [H.measured e]
    exact H.shape e R Q shape

end Hilbert16.CleanRoom.Route
