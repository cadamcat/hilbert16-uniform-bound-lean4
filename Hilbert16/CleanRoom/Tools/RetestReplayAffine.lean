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
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Calculus.RetestCalculatedAffine
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Affine changes in a retest preserve all added references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

/-- The extension of an ordinary affine change fixes the extra ordinary
and free coordinates and acts by the old change on the retained block. -/
theorem replayAlong_affine (replay : ReplayAlongHistory E) (c : Space E.n)
    (L : Space E.n ≃L[ℝ] Space E.n) (old : ((Move.affine E.b c L).calculate E.slots).isSome) :
    ReplayAlongHistory (E.affineTo c L old) := by
  intro J g s u v prim hu hv tick corrected
  let E' := E.affineTo c L old
  have h : E.Earlier E' := E.history.move_earlier (Move.affine E.b c L) old
    (Move.affine_samples E.anchors L old)
  have clock : E.indexAt E' h = id := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag,M,K,N,d,G,b',Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay.prefix h g s u v prim hu hv tick corrected
  rw [clock, Function.id_comp] at chron
  simp only [clock, id_eq] at hit
  let D := H.endpoint
  obtain ⟨c',L',retained⟩ := RetainedAffine.exists_extension p.ordinary E.b c L D.b p.base
  let new := JointGrowth.affineCalculate StackCases.affineListedLaw (c := c') L' D.slots D.history.ready
  let D' := D.affineTo c' L' new
  let out := p.affineMoved retained old new
  have now := p.chronological_affineMoved retained old new chron
  refine D'.reached _ ⟨(D.first_affineTo c' L' new).trans first,out,w,hw,
    ⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2⟩,now,
    fun a => p.affineMoved_points retained old new (sub := v ∘ w) (a := a) (hit a),?_,?_,
    kept.snoc_other (H.move_earlier (Move.affine D.b c' L') new (Move.affine_samples D.anchors L' new))
      (H.move_instructions (Move.affine D.b c' L') new (Move.affine_samples D.anchors L' new))
      (fun h => by cases h) rfl rfl⟩
  · intro a
    refine ⟨(keep a).1,?_,?_⟩
    · intro i l eq fresh
      have fixed := retained.inverse.fixed (D.field.ordinaryInput (D.anchors.point a)) i fresh
      have read : D'.field.ordinaryInput (D'.anchors.point a) i =
          D.field.ordinaryInput (D.anchors.point a) i := by
        change D'.anchors.point a (Fin.castAdd D.k i) = _
        rw [Endpoint.affineTo_point]
        exact (affinePacketInput_ordinary c' D.b L'.symm (D.anchors.point a) i).trans fixed
      exact read.trans ((keep a).2.1 i l eq fresh)
    · intro i l eq fresh
      change D'.anchors.point a (Fin.natAdd D.n i) = _
      rw [Endpoint.affineTo_point]
      exact (affinePacketInput_free c' D.b L'.symm (D.anchors.point a) i).trans ((keep a).2.2 i l eq fresh)
  · change H.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E'.field.core.freeDomain)
    have domain : E'.field.core.freeDomain = E.field.core.freeDomain :=
      (((Move.affine E.b c L).calculate E.slots).get old).property.2 0 |>.1
    rwa [domain]

#print axioms replayAlong_affine

end Hilbert16.CleanRoom
