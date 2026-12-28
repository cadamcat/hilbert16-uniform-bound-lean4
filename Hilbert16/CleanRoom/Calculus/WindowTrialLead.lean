import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.MatchedOrdinaryWindowTrials
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A strict trial lead from the physical cut -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A trial with an earlier ordinary strip can make the room service
read its exact lower cut. The common path-anchor windows are still
available at the shifted start.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,795–817`. -/
theorem WindowFrameTrials.leadsBy_of_earlierStrip {near : Set (ComplexSpace n)} {order : ℕ}
    {A : ControlledPacketTests F b R ι} (X : WindowFrameTrials C near order A)
    (references : FrameReferences C A) (neighbourhood : RealNeighbourhood C near)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) X.tests.start)
    {far : RateThreshold m} {step : ℝ} (earlyStrip : ∀ i, X.tests.start i ≤ X.start i - step)
    (i : ι) (cut : (A.test i).workingAnchor - R.backstep < X.start i - step)
    (early : far.Ready (A.test i).path (X.start i - step)) (start : far.Ready (A.test i).path (X.start i)) :
    X.LeadsBy far step i := by
  refine ⟨cut, early, start, slow.later earlyStrip, fun t past => ?_⟩
  have ray : FreeRay C (A.test i).path (X.start i - step) := by
    intro u late
    have room := ((C.real_domain_product _).mp (references i u (cut.trans late)).1).2
    simpa only [packetRealSourcePath, Fin.append_right] using room
  exact freePathInput_mem neighbourhood X.box_near X.range ray i past

#print axioms WindowFrameTrials.leadsBy_of_earlierStrip

end Hilbert16.CleanRoom
