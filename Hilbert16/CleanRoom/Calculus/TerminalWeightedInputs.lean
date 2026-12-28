import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalOuterProxyClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.CleanRoom.Calculus.TerminalProxyGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.PrelimPackage
/-! # Analytic inputs of the terminal upgrade

The zero subtree supplies the preliminary estimate on the analytic
proxy. Growth and the safe columns use a numerical width, with the
clock cap obtained from the finite inner levels.
Source: `03-separation.tex:321–500,799–930,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The selected prefix supplies a proxy with the inherited clock, and
proxy growth controlled by the depth, the fixed local window, and the
lower rate bound of the datum. -/
theorem exists_selected_proxy_and_growth (P : UniformPrefixFamily D p ell) (hp : 0 < p.val)
    (zero : CoupledSubtreeZero C p ell) {v : ℝ} (v0 : 0 ≤ v)
    (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0) :
    let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
    let K := max v (coupledGrowthClockBound v step p.val)
    ∃ (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth P.coupling.coupled B),
      ProxyNarrowingControls B ∧
      B.comparison = (2 + |P.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
      PreliminaryCoupledDecay P.coupling.coupled B ∧
      ClockValuesAtMost B.far.threshold K ∧ ClockValuesAtMost g.far.threshold K ∧
      g.backstep ≤ max (coupledGrowthWidth 0 step p.val) 1 := by
  dsimp only
  let G := P.coupling.coupled
  let Q := P.coupling.control
  let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
  let K := max v (coupledGrowthClockBound v step p.val)
  obtain ⟨env⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, proxyClock, narrowing, _, comparison⟩ := exists_controlled_coupled_proxy_family_explicit_clockWithin
    G Q env hp controlClock
  obtain ⟨raw, width, rawClock⟩ := exists_coupled_raw_growth_clockWithin G Q
    D.uniform_forward_anchors.rateConstant_positive P.source.rate v0 controlClock boundsClock innerClock innerOffset
  have proxyClock' : ClockValuesAtMost B.far.threshold K := proxyClock.mono (le_max_left _ _)
  have rawClock' : ClockValuesAtMost raw.threshold K := rawClock.mono (le_max_right _ _)
  obtain ⟨g, backstep, growClock⟩ := exists_coupled_proxy_growth_clockWithin G Q B raw hp proxyClock' rawClock'
  have prelim := Packages.separation_zero_subtree_preliminary_proof D D.pathSupply G P.coupling.selection Q B zero
  exact ⟨B, g, narrowing, comparison, prelim, proxyClock', growClock, backstep.trans_le (max_le_max_right _ width)⟩

#print axioms exists_selected_proxy_and_growth

end Hilbert16.CleanRoom
