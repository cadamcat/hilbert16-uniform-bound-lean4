import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-!
# A representative of a finite demand with fixed collar caps

Numerical source controls can read the original finite demand before collar
caps are selected. Restoring unit caps supplies a request for computing an
actual demand map; taking its cap-free demand discards those restored caps.
Source: 03-separation.tex:91–105,185–204; 04-calculus.tex:34–77,407–429.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- Restore unit collar caps to the full finite demand, retaining its actual
ordinary room and domain requirements. -/
def sourceDemandRequest {m n k : ℕ} {b : Space n}
    (δ : CapFreeDemand m n k b) : PacketRequest m n k b where
  labels := δ.labels
  retainedJoins := δ.retainedJoins
  domainUses := δ.domainUses
  minimumSideWeight := δ.minimumSideWeight
  minimumSideWeight_positive := δ.minimumSideWeight_positive
  maximumJoinEpsilon := fun _ => 1
  maximumJoinEpsilon_positive := fun _ => zero_lt_one
  derivatives := δ.derivatives
  derivatives_sublist := δ.derivatives_sublist
  transitions := δ.transitions
  normalizations := δ.normalizations
  jetOrder := δ.jetOrder
  taylorOrder := δ.taylorOrder
  backstep := δ.backstep
  backstep_positive := δ.backstep_positive
  angularBufferPowers := δ.angularBufferPowers
  safeIntervalLength := δ.safeIntervalLength
  safeIntervalLength_positive := δ.safeIntervalLength_positive
  collarWindowConstant := δ.collarWindowConstant
  collarWindowConstant_positive := δ.collarWindowConstant_positive
  ordinary := δ.ordinary
  ordinaryDomainRequirements := δ.ordinaryDomainRequirements

end Hilbert16.OrdinaryPacketPackages
