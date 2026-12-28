import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedCores
/-! # The controls of a request over the trials of an old one

The families of a new request over a graph are carried to the old functions by old trials. These trials satisfy an old working request
when the numerical controls of the new request follow those of the old one: larger side weights and orders, smaller tolerances at the
joins, a smaller backstep, and an ordinary room whose image on the graph lies well inside the old one.
Source: `03-separation.tex:91–112`; `04-calculus.tex:36–77,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The complex germ point of the old chart. -/
def germPoint (b : Space n) (u : Space q) : ComplexSpace (n + q) := fun j => ((Fin.append b u : Space (n + q)) j : ℂ)

variable (G) in
/-- The numerical controls of a new request which follow those of an old working request, as far as the trials over its families read
them. The new ordinary points lie on the graph well inside the old ordinary room, since the trials run back to the ordinary point.
Side weights and orders are chosen after the old request. Source: `03-separation.tex:91–112`; `04-calculus.tex:36–77,795–855`. -/
structure TrialControls (near : Set (ComplexSpace n)) (O : PacketRequest m (n + q) k (Fin.append b u)) (side : ℝ) (jets : ℕ)
    (c : PacketRequest m n k b) : Prop where
  side_le : side ≤ c.minimumSideWeight
  ceilings : ∀ j, 4 * c.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j
  jets_le : jets ≤ c.jetOrder
  taylor_le : jets ≤ c.taylorOrder
  backstep_lt : c.backstep < O.backstep
  close : closure c.ordinary.larger ⊆ near
  room : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b u) (8 * r) ⊆ O.ordinary.larger ∧
    ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧
      G.ordinary.complexInput t ∈ Metric.ball (germPoint b u) r

end Hilbert16.CleanRoom.Series
