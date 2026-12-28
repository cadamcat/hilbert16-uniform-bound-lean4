import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalInnerProxiesClock
import Hilbert16.CleanRoom.Calculus.TerminalLateClock
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.StrongerFarControl
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The control of a selected terminal coupling

On the exact successor family the holomorphic proxies preserve the
coupling's clock allowance and have zero offset. The late threshold adds
the explicit working-anchor comparison, and restriction to the history
states keeps the same control and proxies.
Source: `03-separation.tex:91–112,321–433,1118–1147,1335–1392`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {D : PacketData C}

/-- One numerical bound serves the far thresholds and the proxy clocks on
the actual selected terminal coupling. -/
theorem exists_uniform_terminal_control_on_reply (S : ControlledHistoryFamily D R) (exact : S.Exact)
    {p : Fin m} {ell : Space m} (G : CoupledFamily S.family S.evaluation p ell) (I : InnerProxyInputs G)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    {M v : ℝ} (nonneg : 0 ≤ M) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (familyClock : ClockValuesAtMost S.family.threshold 0)
    (coupledClock : ClockValuesAtMost I.far.threshold v) :
    ∃ P : UniformCoupling S p ell, P.coupled = G ∧
      ClockValuesAtMost P.control.far.threshold (max v (M + 1)) ∧ LateFarDominance S.family P.control.far.threshold ∧
      ∀ hp : 0 < p.val, ClockValuesAtMost (P.control.inner_proxies hp).far.threshold v ∧
        (P.control.inner_proxies hp).offset = 0 := by
  have each (hp : 0 < p.val) :
      ∃ B : CoupledInnerProxies G, ClockValuesAtMost B.far.threshold v ∧ B.offset = 0 :=
    exists_coupled_inner_proxies_clockWithin G I hp coupledClock
  choose proxies proxyClock proxyOffset using each
  let base := CoupledQuantitativeControl.ofInputs I proxies
  obtain ⟨far, farClock, stronger, late⟩ :=
    exists_late_far_threshold_clockWithin S clock nonneg offset familyClock base.far coupledClock
  let Q := CoupledQuantitativeControl.withFar base far stronger
  obtain ⟨P, sameG, sameQ⟩ := exists_uniform_coupling_on_control S exact G Q joins
  refine ⟨P, sameG, ?_⟩
  subst G
  have control : P.control = Q := eq_of_heq sameQ
  rw [control]
  exact ⟨farClock, late, fun hp => ⟨proxyClock hp, proxyOffset hp⟩⟩

#print axioms exists_uniform_terminal_control_on_reply

end Hilbert16.CleanRoom
