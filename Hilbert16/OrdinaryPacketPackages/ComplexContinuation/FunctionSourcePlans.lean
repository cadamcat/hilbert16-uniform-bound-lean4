import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Finite ordinary-function plans inside their holomorphic domain -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.ComplexContinuation

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A finite function-source plan whose whole closed ordinary room stays
inside the prescribed holomorphic domain. All choices precede test families.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
structure FunctionSourcePlan (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) (R : PacketRequest m n k b)
    extends InitialSourcePlan (I.core P) R where
  holomorphic_room : closure working.ordinary.larger ⊆ I.domain

/-- Cut the existing finite source plan by the domain's fixed germ radius.
The same domain radius serves every finite request and every later family.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158. -/
def functionSourcePlan (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) (R : PacketRequest m n k b) :
    FunctionSourcePlan I P R := by
  let radius := cutRadius b I.domain
  let base := fittedSourcePlan (I.core P) R radius (cutRadius_pos b I.domain)
  refine { base with holomorphic_room := ?_ }
  have ball : base.working.ordinary.larger ⊆
      Metric.closedBall (fun j => (b j : ℂ)) (2 * radius) := by
    intro z hz
    exact Metric.ball_subset_closedBall hz.2
  exact (closure_minimal ball Metric.isClosed_closedBall).trans
    (closedBall_cutRadius_subset (I.isOpen.mem_nhds I.contains))

end Hilbert16.OrdinaryPacketPackages.ComplexContinuation
