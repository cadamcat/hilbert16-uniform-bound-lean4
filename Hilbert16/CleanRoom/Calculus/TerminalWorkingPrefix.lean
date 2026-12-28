import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.LateReadyAtWorkingCut
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalInnerProxiesClock
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RootTargets.RootReindex
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Selected prefixes on the working windows

The paths keep their original flag parameters. Analytic estimates use the
working windows of the selected history family.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`;
`04-calculus.tex:40–43,59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Exact selected prefixes over working windows on the original free paths. -/
structure TerminalWorkingPrefix (D : PacketData C) (p : Fin m) (ell : Space m) where
  request : PacketRequest m n k b
  source : ControlledHistoryFamily D request
  coupling : UniformCoupling source p ell
  window : 2 ≤ request.collarWindowConstant
  certified : D.uniform_forward_anchors.certified request source

/-- The selected prefix of one member. -/
abbrev TerminalWorkingPrefix.member (P : TerminalWorkingPrefix D p ell) (q : ℕ) :
    SelectedCoupledPrefix D.pathSupply p ell := P.coupling.selection.selected q

/-- Reindex the selected prefixes and keep both thresholds and the source precision. -/
theorem TerminalWorkingPrefix.exists_on_cofinal_withRate (P : TerminalWorkingPrefix D p ell)
    (exact : P.source.Exact) (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (certified : D.uniform_forward_anchors.certified P.request (P.source.reindexCofinal index cofinal)) :
    ∃ Q : TerminalWorkingPrefix D p ell, Q.request = P.request ∧
      HEq Q.source (P.source.reindexCofinal index cofinal) ∧
      Q.coupling.control.far.threshold = P.coupling.control.far.threshold ∧
      Q.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold ∧
      Q.coupling.coupled.sourcePrecision = P.coupling.coupled.sourcePrecision := by
  let S := P.source.reindexCofinal index cofinal
  let coupled := Hilbert16.RootTargets.reindexCoupled P.coupling.coupled index
  let control := reindexCoupledControl P.coupling.control index
  have below : ∀ j ∈ P.request.retainedJoins, j < p := by
    intro j hj
    have state : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [← state] at hj
    exact (P.member 0).no_later_joins j hj
  obtain ⟨onTail, sameCoupled, sameControl⟩ :=
    exists_uniform_coupling_on_control S (P.source.reindexCofinal_exact index cofinal exact)
      coupled control below
  refine ⟨⟨P.request, S, onTail, P.window, certified⟩, rfl, HEq.rfl, ?_, ?_, ?_⟩
  · have threshold {G₁ G₂ : CoupledFamily S.family S.evaluation p ell}
        (Q₁ : CoupledQuantitativeControl G₁) (Q₂ : CoupledQuantitativeControl G₂)
        (eq : G₁ = G₂) (same : HEq Q₁ Q₂) : Q₁.far.threshold = Q₂.far.threshold := by
      cases eq
      rw [eq_of_heq same]
    exact threshold onTail.control control sameCoupled sameControl
  · exact congrArg (fun G => G.bounds.threshold) sameCoupled
  · exact congrArg (fun G => G.sourcePrecision) sameCoupled

/-- Reindex the selected prefixes and keep both numerical thresholds. -/
theorem TerminalWorkingPrefix.exists_on_cofinal (P : TerminalWorkingPrefix D p ell)
    (exact : P.source.Exact) (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (certified : D.uniform_forward_anchors.certified P.request (P.source.reindexCofinal index cofinal)) :
    ∃ Q : TerminalWorkingPrefix D p ell, Q.request = P.request ∧
      HEq Q.source (P.source.reindexCofinal index cofinal) ∧
      Q.coupling.control.far.threshold = P.coupling.control.far.threshold ∧
      Q.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold := by
  obtain ⟨Q, request, source, control, bounds, _⟩ := P.exists_on_cofinal_withRate exact index cofinal certified
  exact ⟨Q, request, source, control, bounds⟩

/-- The exact selected control and its inner proxies keep their inherited
threshold, with late readiness furnished directly by the working cuts. -/
theorem exists_uniform_terminal_control_atWorkingCut
    (S : ControlledHistoryFamily D R) (exact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (I : InnerProxyInputs G)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    {v : ℝ} (coupledClock : ClockValuesAtMost I.far.threshold v) :
    ∃ P : UniformCoupling S p ell, P.coupled = G ∧
      ClockValuesAtMost P.control.far.threshold v ∧ LateFarDominance S.family P.control.far.threshold ∧
      ∀ hp : 0 < p.val, ClockValuesAtMost (P.control.inner_proxies hp).far.threshold v ∧
        (P.control.inner_proxies hp).offset = 0 := by
  have each (hp : 0 < p.val) :
      ∃ B : CoupledInnerProxies G, ClockValuesAtMost B.far.threshold v ∧ B.offset = 0 :=
    exists_coupled_inner_proxies_clockWithin G I hp coupledClock
  choose proxies proxyClock proxyOffset using each
  let Q := CoupledQuantitativeControl.ofInputs I proxies
  obtain ⟨P, sameG, sameQ⟩ := exists_uniform_coupling_on_control S exact G Q joins
  refine ⟨P, sameG, ?_⟩
  subst G
  have control : P.control = Q := eq_of_heq sameQ
  rw [control]
  exact ⟨coupledClock, lateFarDominance_atWorkingCut S Q.far.threshold,
    fun hp => ⟨proxyClock hp, proxyOffset hp⟩⟩

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth.SelectedRateEstimates

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest C Q}
  {availability : PacketAvailability C plan} {rate : ℝ}
  {S : SelectedHistoryFamily availability rate R} {growth : PacketRequest m n k b → ℝ}

/-- The bound on a selected rate reply lists no tuning-clock comparison. -/
theorem clockFree (h : SelectedRateEstimates S growth) : S.bounds.threshold.ClockFree := by
  obtain ⟨B, eq, _⟩ := h
  rw [eq]
  exact (RateFamily.rates B.threshold_expressions).clockFree

end Hilbert16.CleanRoom.JointGrowth.SelectedRateEstimates

#print axioms Hilbert16.CleanRoom.TerminalWorkingPrefix.exists_on_cofinal_withRate
#print axioms Hilbert16.CleanRoom.TerminalWorkingPrefix.exists_on_cofinal
#print axioms Hilbert16.CleanRoom.exists_uniform_terminal_control_atWorkingCut
#print axioms Hilbert16.CleanRoom.JointGrowth.SelectedRateEstimates.clockFree
