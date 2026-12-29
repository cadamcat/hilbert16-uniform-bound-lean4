import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearCenters
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivativeSupport
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalOldJoinDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GoodSlope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyCoupling
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SlowWindow
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Transport
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {ν : Retest.FlagExponent m}
  {R : PacketRequest m n k b}

namespace Packages

end Packages

/-- The coefficient values converge by continuity of their fixed ordinary
representative on the same extracted target sequence. -/
theorem FirstLeafTargetWindow.coefficient_tendsto {T : PacketTargets C R}
    {indices : ℕ → ℕ} (W : FirstLeafTargetWindow C D ν T indices) :
    Tendsto (fun q => T.coefficientValue ν (indices (W.subsequence q)))
      atTop (𝓝 (W.family.coefficient true W.limit)) := by
  have hc := ((C.coefficient true (exponentCoordinates m ν)).analytic
    (fun j => (W.limit j : ℂ)) W.coefficient_room).continuousAt.tendsto
  have h := hc.comp W.ordinary_converges
  have heq : W.family.coefficient true W.limit =
      (C.coefficient true (exponentCoordinates m ν)).value (fun j => (W.limit j : ℂ)) :=
    congrArg (fun e : Space m => (C.coefficient true e).value (fun j => (W.limit j : ℂ)))
      (Function.update_eq_self (packetLastBand C) (exponentCoordinates m ν))
  rw [heq]
  exact h

end Hilbert16.Blueprint
