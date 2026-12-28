import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.UniformFamilies
/-!
# Differentiated bounds at a raised threshold

The differentiated packet bounds of a family remain valid at any gated threshold above their
own: every field uses its threshold only as a readiness hypothesis, so restricting to fewer
ready points keeps all constants.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private def packetSourceRaiseThreshold {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (s : PacketSource E sign j H)
    (hReady : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    PacketSource E sign j H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hReady z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hReady z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hReady z.re hr)

/-- The bounds of a family at a gated threshold above their own and a given gated threshold.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127. -/
theorem exists_raised_bounds {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H) :
    ∃ B' : DifferentiatedPacketBounds A E, familyGate A B'.threshold ∧
      ThresholdAbove A B'.threshold B.threshold ∧ ThresholdAbove A B'.threshold H := by
  exact Hilbert16.PackageProofs.TerminalIsolation.exists_raised_bounds B hH

end Hilbert16.Separation
