import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestSolvedNamedMaps
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
/-! # The retained history after a named solve

Source: `04-calculus.tex:1018–1049,1068–1076`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matched regular solve keeps all earlier comparisons on the
actual solved room and appends its two selected graph inputs. -/
theorem EmbeddedFreeSteps.solved {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {sub t : ℕ → ℕ} (steps : p.EmbeddedFreeSteps sub) (stage : p.SameStage sub)
    (before : p.MatchesAlongFree) (pass : p.Passive)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx) (regW : Stage.Regular YW (p.slot ∘ idx))
    (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
    (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
    (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
    (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a))))
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sW a))))
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint)
    (insertion : p.sameInsertion out) (names : out.slot = p.slot)
    (operation : p.step (.solve bU u idx) (.solve bW u (p.slot ∘ idx)))
    (clock : ∀ a, sub (sW a) = sU (t a)) : out.EmbeddedFreeSteps t := by
  let E := HU.endpoint
  let D := HW.endpoint
  let E' := (HU.implicit idx regU okU sU strictU alongU).endpoint
  let D' := (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint
  let a : E.Earlier E' := HU.implicit_earlier idx regU okU sU strictU alongU
  let b : D.Earlier D' := HW.implicit_earlier (p.slot ∘ idx) regW okW sW strictW alongW
  have inputE := HU.implicit_inputAt idx regU okU sU strictU alongU a
  have inputD := HW.implicit_inputAt (p.slot ∘ idx) regW okW sW strictW alongW b
  have timeE := HU.implicit_indexAt idx regU okU sU strictU alongU a
  have timeD := HW.implicit_indexAt (p.slot ∘ idx) regW okW sW strictW alongW b
  have maps := p.solved_adjacent_maps before pass idx regU regW okU okW sU sW strictU strictW
    alongU alongW out insertion names
  have sameNames (i : Fin (E.d+1)) : (out.slot i).val = (p.slot i).val :=
    congrArg (fun embed => (embed i).val) names
  refine steps.append_nonstore stage (out := out)
    ⟨insertion.1.symm,insertion.2.1.symm,pass,insertion.2.2.2.symm⟩ rfl sameNames
    a b ?_ ?_ operation rfl ?_ maps
  · rw [inputE,timeE]
    exact HU.implicit_endpoint_path idx regU okU sU strictU alongU
  · rw [inputD,timeD]
    exact HW.implicit_endpoint_path (p.slot ∘ idx) regW okW sW strictW alongW
  · rw [timeE,timeD]
    exact clock

#print axioms EmbeddedFreeSteps.solved

end Hilbert16.CleanRoom.Retention
