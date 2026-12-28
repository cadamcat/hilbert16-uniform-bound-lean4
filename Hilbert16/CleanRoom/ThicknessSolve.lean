import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.CleanRoom.ImplicitMove
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessEquation
/-! # The retained thickness coordinate at a regular solve

Choose the final unknown block after the additional ordinary
coordinate. Erasing and inserting the unknowns both leave that
coordinate unchanged.
Source: `05-elimination.tex:254–262,319–332,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {v : Space q}
  {Z : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c v)}
  {B : PacketRegimeWitness (Z 0).core} {time : ℕ → ℕ} {u : ℝ}

theorem ThicknessEquation.solve (H : StageHistory source Z B) {h : I.Earlier H.endpoint}
    {j : Fin N} (eq : R.ThicknessEquation h u time (Fin.castAdd q j))
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Z idx)
    (ok : (Stage.solveWithRaws Z B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Z B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    R.ThicknessEquation (h.trans (H.implicit_earlier idx reg ok s strict along)) u (time ∘ s) j := by
  let tail := H.implicit_earlier idx reg ok s strict along
  have clock := H.implicit_indexAt idx reg ok s strict along tail
  have graph := H.implicit_inputAt idx reg ok s strict along tail
  have carried := eq.extend tail (l := j) rfl
  rw [← show time ∘ _ = time ∘ s from congrArg (fun f => time ∘ f) clock]
  refine carried ?_ ?_
  · intro x
    rw [graph]
    let J := (Stage.solveWithRaws Z B idx H.ready reg).get ok
    change J.input x (Fin.castAdd K (Fin.castAdd q j)) = x (Fin.castAdd K j)
    simp only [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
    rfl
  · refine Eventually.of_forall fun i => ?_
    rw [H.implicit_anchors idx reg ok s strict along, clock]
    change eraseGraphState (B.point (s i)) (Fin.castAdd K j) =
      B.point (s i) (Fin.castAdd K (Fin.castAdd q j))
    simp only [eraseGraphState, Fin.append_left]

#print axioms ThicknessEquation.solve

end Hilbert16.CleanRoom.LiftRequest
