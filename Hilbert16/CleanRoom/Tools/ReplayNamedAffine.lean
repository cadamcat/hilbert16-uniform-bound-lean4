import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MoveRecords
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.RetestAffineMove
import Hilbert16.CleanRoom.Calculus.RetestCalculatedAffine
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedOrdinaryMove
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestMovedBackgrounds
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
/-! # Replaying an affine coordinate change with retained names

Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D}

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The extended affine calculation fixes the inserted ordinary
coordinates and keeps the selected free reference values. All earlier
coordinate comparisons hold on each admitted regime of the output. -/
theorem replay_named_affine [flag : Retention.StoreFlag] (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (old : ((Move.affine E.b c L).calculate E.slots).isSome)
    {sub track : ℕ → ℕ} (same : p.SameStage sub) (passive : p.Passive)
    (embedded : p.EmbeddedFreeSteps sub) (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention (E.affineTo c L old) V,
        out.sameInsertion p ∧ (∃ j, p.StepRecord out (Move.affine E.b c L).instruction j) ∧ out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = (E.affineTo c L old).anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧
        V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ out.free ∈ (E.affineTo c L old).field.core.freeDomain) ∧
        p.ClosesTo out sub sub ∧
        ∃ g : D.Earlier V, D.indexAt V g = id := by
  obtain ⟨c',L',retained⟩ := RetainedAffine.exists_extension p.ordinary E.b c L D.b p.base
  let M := Move.affine E.b c L
  let N := Move.affine D.b c' L'
  let new := JointGrowth.affineCalculate StackCases.affineListedLaw (c := c') L' D.slots D.history.ready
  let pointsE := Move.affine_samples E.anchors L old
  let pointsD := Move.affine_samples D.anchors L' new
  let V := D.affineTo c' L' new
  let out := p.affineMoved retained old new
  have pass : out.Passive := ⟨passive.1,fun j added =>
    ((retained.2.2 j added).1).symm.trans (passive.2 j added)⟩
  have ins : p.sameInsertion out := ⟨HEq.rfl,HEq.rfl,pass,rfl⟩
  have step : p.step M.instruction N.instruction :=
    Or.inr (Or.inl ⟨c,L,c',L',rfl,rfl,retained⟩)
  have sameOut : p.moved M N old new pointsE pointsD p.ordinary (fun i => (retained.1 i).2) = out := rfl
  have comparison := MatchesAlongFree.moved p M N old new pointsE pointsD p.ordinary
    (fun i => (retained.1 i).2) before (p.project_affine retained)
  have series := p.moved_backgroundSeries M N old new pointsE pointsD p.ordinary
    (fun i => (retained.1 i).2) bg N.ordinary_tendsto (fun x => retained.project x)
  have path := EmbeddedFreeSteps.moved (p := p) (M := M) (N := N) (old := old) (new := new)
    (oldSamples := pointsE) (newSamples := pointsD) (ordinary := p.ordinary) (base := fun i => (retained.1 i).2)
    embedded same passive (sameOut.symm ▸ ins) step
  refine V.reached _ ⟨D.first_affineTo c' L' new,out,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    ⟨N.instruction,StepRecord.of_slots step (ActualStep.move D N new pointsD) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      pass rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt (E.affineTo c L old) o = M.input E.k := E.history.move_inputAt M old pointsE o
        have inD : D.inputAt V n = N.input D.k := D.history.move_inputAt N new pointsD n
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x =>
          p.moved_map M N old new pointsE pointsD p.ordinary (fun i => (retained.1 i).2) passive pass step x)⟩,
    pass,p.sameStage_affineMoved retained old new same,sameOut ▸ comparison,sameOut ▸ series,sameOut ▸ path,
    fun a => p.affineMoved_points retained old new (sub := sub) (a := a) (hit a),?_,?_,?_,?_⟩
  · intro a
    refine ⟨(keep a).1,?_,?_⟩
    · intro i l eq fresh
      have fixed := retained.inverse.fixed (D.field.ordinaryInput (D.anchors.point a)) i fresh
      have read : V.field.ordinaryInput (V.anchors.point a) i =
          D.field.ordinaryInput (D.anchors.point a) i := by
        change V.anchors.point a (Fin.castAdd D.k i) = _
        rw [Endpoint.affineTo_point]
        exact (affinePacketInput_ordinary c' D.b L'.symm (D.anchors.point a) i).trans fixed
      exact read.trans ((keep a).2.1 i l eq fresh)
    · intro i l eq fresh
      change V.anchors.point a (Fin.natAdd D.n i) = _
      rw [Endpoint.affineTo_point]
      exact (affinePacketInput_free c' D.b L'.symm (D.anchors.point a) i).trans ((keep a).2.2 i l eq fresh)
  · change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ (E.affineTo c L old).field.core.freeDomain)
    have domain : (E.affineTo c L old).field.core.freeDomain = E.field.core.freeDomain :=
      (((Move.affine E.b c L).calculate E.slots).get old).property.2 0 |>.1
    rwa [domain]

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · exact closed.advance (E.history.move_earlier M old pointsE) (D.history.move_earlier N new pointsD)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ (p.sameStage_affineMoved retained old new same) pass
        (sameOut ▸ comparison)
        (fun _ => FrontRoomAt.afterMove (E := E) (M := M) (old := old) (oldSamples := pointsE) out)
        (fun pairs c r nm => ClosedPairs.moved (p := p) (M := M) (N := N) (old := old) (new := new)
          (oldSamples := pointsE) (newSamples := pointsD) (ordinary := p.ordinary)
          (base := fun i => (retained.1 i).2) pairs c r nm same passive (sameOut.symm ▸ ins) step
          (fun h => Bool.noConfusion h))
    · exact closed.advance (E.history.move_earlier M old pointsE) (D.history.move_earlier N new pointsD)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ (p.sameStage_affineMoved retained old new same) pass
        (sameOut ▸ comparison)
        (fun _ => FrontRoomAt.afterMove (E := E) (M := M) (old := old) (oldSamples := pointsE) out)
        (fun pairs c r nm => ClosedPairsFront.moved (p := p) (M := M) (N := N) (old := old) (new := new)
          (oldSamples := pointsE) (newSamples := pointsD) (ordinary := p.ordinary)
          (base := fun i => (retained.1 i).2) pairs c r nm same passive (sameOut.symm ▸ ins) step
          (fun h => Bool.noConfusion h))
  · let g := D.history.move_earlier N new pointsD
    exact ⟨g,D.history.move_indexAt N new pointsD g⟩

#print axioms replay_named_affine

end Hilbert16.CleanRoom.Retention
