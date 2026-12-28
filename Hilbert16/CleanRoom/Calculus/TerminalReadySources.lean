import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalEnvelopeClock
import Hilbert16.CleanRoom.Calculus.TerminalInputsAt
import Hilbert16.CleanRoom.Calculus.TerminalLateClock
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.UniformFamilies
/-! # Terminal sources with their numerical margin

The terminal comparison uses the common envelope of its actual coupled
sources and the growth of the selected coupling. Keeping the clock of the
envelope permits a margin that uses only the coupled threshold and growth
budgets, the request and its rate constant.
Source: `03-separation.tex:91–112,435–500,765–794,1335–1427`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At the last-band request, the selected growth and coupled threshold
control the source margin without a separate clock allowance for the envelope. -/
theorem terminalSourcesAtMargin_of_selected_growth (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    (zero : ∀ q, EarlierTerminalZero (P.member q) a)
    (room : ∀ sign, P.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell (packetLastBand C) a)).domain)
    (earlier : ∀ c, c ∈ earlierChildSet C (packetLastBand C) ell a → ∀ sign t,
      t ∈ P.request.ordinary.larger →
      (C.coefficient sign (Function.update ell (packetLastBand C) c)).value t = 0)
    (uses : ∀ sign, (⟨sign, PacketLabel.child (packetLastBand C)
        (prefixCoefficients ell (packetLastBand C)) a, none, packetLastBand C, .collar⟩ :
        PacketDomainUse m) ∈ P.request.domainUses)
    (transition : ∀ sign, ∃ budget, a < budget ∧
      (⟨sign, packetLastBand C, prefixCoefficients ell (packetLastBand C), budget⟩ :
        TransitionRequest m) ∈ P.request.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ P.request.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign (packetLastBand C)
            (prefixCoefficients ell (packetLastBand C))) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C) c)).domain)
    (floor : P.source.StartFloor)
    (far : LateFarDominance P.source.family P.coupling.control.far.threshold)
    {vFar vGrowth wGrowth : ℝ} (growth : CoupledGrowth P.coupling.coupled)
    (growthClock : ClockValuesAtMost growth.threshold vGrowth) (growthBack : growth.backstep ≤ wGrowth)
    (farClock : ClockValuesAtMost P.coupling.control.far.threshold vFar) :
    TerminalSourcesAtMargin P a zero (terminalInputsMargin P.request.backstep vFar vGrowth vFar wGrowth
      D.uniform_forward_anchors.rateConstant P.request.safeIntervalLength + 4) := by
  obtain ⟨envelope, envelopeClock⟩ :=
    exists_coupledSourceEnvelope_clockWithin P.coupling.coupled P.coupling.control farClock
  exact exists_uniform_terminal_source_at D P a zero room earlier uses transition floor far growth growthClock
    growthBack envelope envelopeClock farClock

#print axioms terminalSourcesAtMargin_of_selected_growth

end Hilbert16.CleanRoom
