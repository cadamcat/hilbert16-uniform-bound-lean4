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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PairedMove
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
/-! # The correction at a solved slot and its earlier inputs

Erasure at the selected indices and insertion of the real root fix all
free variables. The displacement bound for the root therefore composes
with a correction already controlled on the earlier part of the list.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {Tag : Type} {m n k d q k₁ : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
  (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
  (s : ℕ → ℕ) (strict : StrictMono s)
  (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
    (fun a => eraseGraphState (B.point (s a))))

set_option maxHeartbeats 1500000 in
theorem implicit_small {ρ : ℕ → ℝ} {pw : ℕ}
    (move : PowerMove (B.point ∘ s)
      (((Stage.solveWithRaws Y B idx H.ready reg).get ok).input ∘ along.choose.point)
      (ρ ∘ s) pw) :
    let E := (H.implicit idx reg ok s strict along).endpoint
    let tail := H.implicit_earlier idx reg ok s strict along
    tail.Small (ρ ∘ s) pw ∧
    ∀ {U : Endpoint source} (h : U.Earlier H.endpoint) (free : Fin k₁ → Fin k),
      h.Small ρ pw →
      RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
      (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
      (h.trans tail).Small (ρ ∘ H.endpoint.indexAt E tail) pw := by
  let tail := H.implicit_earlier idx reg ok s strict along
  have clock := H.implicit_indexAt idx reg ok s strict along tail
  have graph := H.implicit_inputAt idx reg ok s strict along tail
  have small : tail.Small (ρ ∘ s) pw := by
    unfold Endpoint.Earlier.Small
    rw [clock, graph]
    exact move
  refine ⟨small, ?_⟩
  intro U h free prior room unit
  refine prior.trans (tail := tail) (by rw [clock]; exact small) free room ?_ unit
  refine Eventually.of_forall fun i j => ?_
  rw [clock, graph, H.implicit_anchors idx reg ok s strict along]
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  change J.input (eraseGraphState (B.point (s i))) (Fin.natAdd (n + q) (free j)) =
    B.point (s i) (Fin.natAdd (n + q) (free j))
  rw [J.input_free]
  simp only [eraseGraphState, Fin.append_right]

#print axioms implicit_small

end Hilbert16.CleanRoom.StageHistory
