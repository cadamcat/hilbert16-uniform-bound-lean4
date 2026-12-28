import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
/-! # Exact selection of anchors for a regular square system -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {c : Space l} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 4000000 in
/-- If the earlier samples eventually satisfy the equations, select the tail on
which the actual implicit branch gives those samples exactly. This
selection belongs to the solve's own clock. -/
theorem exact_regular_system_eventually (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0) :
    ∃ (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
      (s : ℕ → ℕ) (strict : StrictMono s)
      (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
        (fun a => eraseGraphState (B.point (s a)))),
      ∀ a, H.endpoint.inputAt (H.implicit idx reg ok s strict along).endpoint
        (H.implicit_earlier idx reg ok s strict along)
        ((H.implicit idx reg ok s strict along).endpoint.anchors.point a) = B.point (s a) := by
  obtain ⟨_, ok, s, strict, along⟩ := calculus.2.1 H idx reg
  let W := H.implicit idx reg ok s strict along
  let h := H.implicit_earlier idx reg ok s strict along
  have kept := H.implicit_anchorsKept idx reg ok s strict along zero h
  obtain ⟨N, tail⟩ := eventually_atTop.mp kept
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  let s' := s ∘ t
  have hs' := strict.comp ht
  have along' : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s' a))) := by
    refine ⟨reindex along.choose t ht, ?_⟩
    funext a
    change along.choose.point (t a) = _
    rw [along.choose_spec]
    rfl
  refine ⟨ok,s',hs',along',fun a => ?_⟩
  let h' := H.implicit_earlier idx reg ok s' hs' along'
  have old := tail (t a) (Nat.le_add_left _ _)
  unfold Endpoint.AnchorsKept at kept
  change H.endpoint.inputAt W.endpoint h (W.endpoint.anchors.point (t a)) =
    B.point (H.endpoint.indexAt W.endpoint h (t a)) at old
  rw [H.implicit_inputAt idx reg ok s strict along h,
    H.implicit_anchors idx reg ok s strict along, H.implicit_indexAt idx reg ok s strict along h] at old
  rw [H.implicit_inputAt idx reg ok s' hs' along' h',
    H.implicit_anchors idx reg ok s' hs' along']
  exact old

#print axioms exact_regular_system_eventually

end Hilbert16.CleanRoom.StageHistory
