import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-! # Cap-free demand of the coordinate preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- A cap-free demand with collar caps restored. -/
private def requestWithCaps {m n k : ℕ} {b : Space n} (D : CapFreeDemand m n k b)
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) : PacketRequest m n k b where
  labels := D.labels
  retainedJoins := D.retainedJoins
  domainUses := D.domainUses
  minimumSideWeight := D.minimumSideWeight
  minimumSideWeight_positive := D.minimumSideWeight_positive
  maximumJoinEpsilon := ε
  maximumJoinEpsilon_positive := hε
  derivatives := D.derivatives
  derivatives_sublist := D.derivatives_sublist
  transitions := D.transitions
  normalizations := D.normalizations
  jetOrder := D.jetOrder
  taylorOrder := D.taylorOrder
  backstep := D.backstep
  backstep_positive := D.backstep_positive
  angularBufferPowers := D.angularBufferPowers
  safeIntervalLength := D.safeIntervalLength
  safeIntervalLength_positive := D.safeIntervalLength_positive
  collarWindowConstant := D.collarWindowConstant
  collarWindowConstant_positive := D.collarWindowConstant_positive
  ordinary := D.ordinary
  ordinaryDomainRequirements := D.ordinaryDomainRequirements

private theorem requestWithCaps_self {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) :
    requestWithCaps R.capFree R.maximumJoinEpsilon R.maximumJoinEpsilon_positive = R :=
  rfl

/- Proof sketch. The full capFree equality retains transitions, labels, uses,
all controls other than collar caps, derivative words, domain requirements
and the actual ordinary room. coordinateSource adds lists determined by
the retained transitions. coordinatePrepare cuts the same ordinary room
by the same radius one. Substitute those fields and use proof irrelevance;
taking capFree forgets the only remaining difference, the collar caps. -/
/-- Coordinate preparation depends only on the full cap-free demand.
Source: 04-calculus.tex:46–77,101–109. -/
theorem coordinatePrepare_capFree {m n k : ℕ} {b : Space n}
    (R R' : PacketRequest m n k b) (hR : R.capFree = R'.capFree) :
    (coordinatePrepare R).capFree = (coordinatePrepare R').capFree := by
  rw [← requestWithCaps_self R, ← requestWithCaps_self R', hR]
  rfl

end Hilbert16.OrdinaryPacketPackages
