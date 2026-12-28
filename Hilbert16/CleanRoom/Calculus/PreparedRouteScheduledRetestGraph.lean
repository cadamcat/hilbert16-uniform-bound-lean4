import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Limiting roots of the two scheduled solves -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ} {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {PU : OrdinaryImplicitProblem TU GU NU q bU u} {PW : OrdinaryImplicitProblem TW GW NW q bW u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}


/-- Read commuting limiting roots from the actual prepared solve pair.
The same pair supplies the retained calculated arrays separately.
Source: `04-calculus.tex:1090–1101,1107–1133`. -/
theorem limitingGraph_commutes (old : ScheduledPreparedRegularStep SU YU BU)
    (new : ScheduledPreparedRegularStep SW YW BW)
    (π : Space (NW + q) →L[ℝ] Space (NU + q)) (base : π (Fin.append bW u) = Fin.append bU u)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q, π (Fin.append t x) = Fin.append (t ∘ sigma) x)
    (equationGerms : ∀ i, ((PW.equation i).tree.array true).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((PU.equation i).tree.array true).coeff 0)) :
    π ∘ new.graph.ordinary.realInput =ᶠ[𝓝 bW] old.graph.ordinary.realInput ∘ (fun t => t ∘ sigma) :=
  old.graph.ordinary.commutes_of_retained_coefficients new.graph.ordinary π base sigma select equationGerms

#print axioms limitingGraph_commutes

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep
