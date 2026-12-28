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
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestBackgroundHistory
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
/-! # The common formal comparison at each actual regular square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected regular square compares its actual old slots and
backgrounds after the two maps from its retained input configuration. -/
def RetainedImplicitTransition (source : RootCertificate P A) : Prop :=
  ∀ {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V') (s : ℕ → ℕ),
    p.SameStage s → p.Passive → p.sameInsertion out → ActualStep U U' i →
    ActualStep V V' j → p.step i j → i.solves → p.BackgroundSeries → U.d = V.d →
    (∀ slot, out.arrays slot) ∧ out.BackgroundSeries

/-- The joint implicit transition in particular supplies the background
comparison used by the already established chronological induction. -/
theorem RetainedImplicitTransition.background (h : RetainedImplicitTransition source) :
    Retention.ImplicitBackgroundSeries source :=
  fun p out s same pass ins left right step solved bg count => (h p out s same pass ins left right step solved bg count).2

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar comparison follows from the joint adjacent square
law because the entire earlier matched history supplies the background
series at its incoming stage. -/
theorem RetainedImplicitTransition.scalar (h : RetainedImplicitTransition source) :
    RetainedImplicitSeries source := by
  intro TU TW MU KU NU MW KW NW dU dW q GU GW bU bW u YU YW BU BW HU HW p sub chron
    idx regU regW okU okW sU sW strictU strictW alongU alongW out ins
  obtain ⟨sigma,ord,base,first⟩ := p.split_unknowns (HU := HU) (HW := HW) chron.2.1
  have action : p.step (.solve bU u idx) (.solve bW u (p.slot ∘ idx)) := by
    right; right; right; right; left
    refine ⟨NU,NW,q,bU,bW,u,idx,rfl,rfl,rfl,rfl,?_⟩
    intro j
    change p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j
    rw [show p.ordinary (Fin.natAdd NU j) = passiveSigma sigma q (Fin.natAdd NU j) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_right]
  have background := chron.backgroundSeries_of_implicit h.background
  exact (h p out sub chron.1 chron.2.1 ins
    (ActualStep.solve HU idx regU okU sU strictU alongU)
    (ActualStep.solve HW (p.slot ∘ idx) regW okW sW strictW alongW)
    action True.intro background chron.count).1

#print axioms RetainedImplicitTransition.background
#print axioms RetainedImplicitTransition.scalar

end Hilbert16.CleanRoom
