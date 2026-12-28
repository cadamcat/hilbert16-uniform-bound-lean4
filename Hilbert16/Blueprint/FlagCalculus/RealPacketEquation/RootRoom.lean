import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `PacketRealImplicitRoom.root_room`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

namespace Packages

end Packages

/-- The selected real root lies in the original full unknown ball. -/
theorem PacketRealImplicitRoom.root_room {S : RealSquarePacketSystem P}
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {y : Space (n + k)} (hy : y ∈ R.problem.sourceDomain) :
    B.value y ∈ Metric.closedBall root R.problem.radius := by
  have h : B.value y ∈ Metric.closedBall R.problem.root R.problem.radius :=
    Metric.closedBall_subset_closedBall
      (by linarith [R.problem.radius_positive]) (B.inside y hy)
  simpa only [R.root_eq] using h
