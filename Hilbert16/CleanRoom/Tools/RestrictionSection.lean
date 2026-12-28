import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # Exact restriction of anchors on the last ordinary zero section -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace Move

theorem section_input_sample {l k : ℕ} (x : Space ((l + 1) + k))
    (zero : x (Fin.castAdd k (Fin.last l)) = 0) :
    insert l k (remove l k x) = x := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => simpa [insert] using zero.symm
    | cast j => simp [insert, remove]
  | right j => simp [insert, remove]

end Move

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) 0}
  {B : PacketRegimeWitness (Y 0).core}

namespace StageHistory

theorem exact_section (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (zero : ∀ a, B.point a (Fin.castAdd K (Fin.last l)) = 0) :
    ∃ (Z : Endpoint source) (C : Segment H.endpoint H.endpoint Z),
      C.Plain ∧ C.Hits ∧ C.changes = [.restrict l] ∧ Z.n = l := by
  let M := Move.section l
  obtain ⟨ok, _⟩ := (calculus.1 H.endpoint).2.1 M
  have inv (a : ℕ) : M.input K (M.sample K B.point a) = B.point a :=
    Move.section_input_sample _ (zero a)
  have ord : Tendsto (fun a i => M.sample K B.point a (Fin.castAdd K i))
      atTop (𝓝 (0 : Space l)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [M, Move.sample, Move.remove, Fin.append_left, Pi.zero_apply] using
      tendsto_pi_nhds.mp B.ordinary_converges i.castSucc
  let points := M.regime_at_hits Y ok B _ inv ord
  let W := H.move M ok points
  let h := H.move_earlier M ok points
  have expands : H.endpoint.instructions ++ (Change.restrict (m := H.endpoint.m) (k := H.endpoint.k) l).instructions =
      W.endpoint.instructions := (H.move_instructions M ok points).symm
  let C := Segment.single h rfl rfl (.restrict l) expands
  have plain : C.Plain := ⟨rfl, rfl⟩
  refine ⟨W.endpoint, C, plain, plain.hits ?_, rfl, rfl⟩
  intro a
  rw [plain.input, plain.index]
  change H.endpoint.inputAt W.endpoint h (W.endpoint.anchors.point a) =
    B.point (H.endpoint.indexAt W.endpoint h a)
  rw [H.move_inputAt M ok points h, H.move_indexAt M ok points h, H.move_anchors M ok points]
  exact inv a

end StageHistory

#print axioms Move.section_input_sample
#print axioms StageHistory.exact_section

end Hilbert16.CleanRoom
