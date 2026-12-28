import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftSourceMechanism
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Copying selected supported sources under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Keep the original mechanism, source value, cost and all precision
constants. Only the certificates of the same region and baseline are moved.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
def PacketSource.reselectRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (E.reselectRealLift C L hL) sign j H where
  mechanism := S.mechanism.reselectRealLift C L hL
  value := S.value
  support := Eq.mp (congrArg (fun U => Function.support S.value ⊆ U)
    (sourceMechanism_reselect_region_baseline C L hL E sign S.mechanism).1.symm) S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hready hv => Eq.mp
    (congrArg (fun baseline : ℂ → ℝ => S.costLower * baseline z ≤ S.cost z)
      (sourceMechanism_reselect_region_baseline C L hL E sign S.mechanism).2.symm)
    (S.cost_comparison z hz hready hv)
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

end Hilbert16.Blueprint
