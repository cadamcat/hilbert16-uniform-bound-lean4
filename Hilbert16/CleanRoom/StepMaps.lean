import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Transport
/-! # The input maps of single history steps

A store and a selection read the same inputs, a move reads them through
its input map, and a regular solve through its graph map.
Source: `04-calculus.tex:95–127,1068–1105`, `05-elimination.tex:256–262,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem absorb_inputAt (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok)
    (h : H.endpoint.Earlier (H.absorb f adm ok pos stored).endpoint) :
    H.endpoint.inputAt (H.absorb f adm ok pos stored).endpoint h = id :=
  (Endpoint.at_last_step (H.absorb_path f adm ok pos stored)).choose_spec.1

theorem move_inputAt {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point))
    (h : H.endpoint.Earlier (H.move M ok points).endpoint) :
    H.endpoint.inputAt (H.move M ok points).endpoint h = M.input k :=
  (Endpoint.at_last_step (E := (H.move M ok points).endpoint) (D := H.endpoint)
    (i := M.instruction) (f := M.input k) (s := id) rfl).choose_spec.1

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem implicit_inputAt (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (h : H.endpoint.Earlier (H.implicit idx reg ok s strict along).endpoint) :
    H.endpoint.inputAt (H.implicit idx reg ok s strict along).endpoint h =
      ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input :=
  (Endpoint.at_last_step (E := (H.implicit idx reg ok s strict along).endpoint) (D := H.endpoint)
    (i := .solve b u idx) (f := ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input)
    (s := s) (H.implicit_path idx reg ok s strict along)).choose_spec.1

end solve

end StageHistory

#print axioms StageHistory.absorb_inputAt
#print axioms StageHistory.move_inputAt
#print axioms StageHistory.implicit_inputAt

end Hilbert16.CleanRoom
