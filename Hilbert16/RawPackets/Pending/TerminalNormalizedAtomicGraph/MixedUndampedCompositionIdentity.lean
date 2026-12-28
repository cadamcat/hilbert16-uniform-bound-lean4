import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The full undamped composition and old independent derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

theorem mixedUndampedLeftArguments_original {x : Space a} (hx : x ∈ K.domain) :
    mixedUndampedLeftArguments C U.cut x = mixedUndampedEndpointArguments C U.cut true x := by
  unfold mixedUndampedLeftArguments mixedUndampedEndpointArguments mixedDampedEndpointArguments
  rw [(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  rfl

theorem mixedUndampedCompositeArguments_original (L : BoundedAnalyticOperation a) {x : Space a}
    (hx : x ∈ K.domain)
    (hleft : L.value (mixedUndampedLeftArguments C U.cut x) =
      K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1)) :
    mixedUndampedCompositeArguments (S := S) C U.cut L x = mixedUndampedMiddleArguments (S := S) C U.cut x := by
  unfold mixedUndampedCompositeArguments
  rw [hleft]
  have hL : (C.layout x).1 ≠ 0 := ((C.admitted x).mp hx).1.ne'
  simp only [mixedFiniteMiddleParameters,mixedUndampedMiddleArguments,mixedReciprocalMiddleLength,
    mixedReciprocalMiddleDamping]
  rw [mixedProfiles_eq_finite S.left _ _ _ _ hL,mixedProfiles_eq_finite S.right _ _ _ _ hL]

variable (F : Bool → MixedFiniteFlowOperation C)

theorem mixed_undamped_first_ordinary_value {x : Space a} (hx : x ∈ mixedUndampedCutDomain C U)
    (hb : mixedUndampedLeftArguments C U.cut x ∈ ball (F true).operation.center (F true).operation.radius) :
    (F true).operation.value (mixedUndampedLeftArguments C U.cut x) =
      K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp hx.1
  have hc : δ < 1/2 := hx.2
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,by linarith only [hc]⟩
  rw [mixedUndampedLeftArguments_original C U hx.1] at hb ⊢
  exact ((F true).endpoint_identity δ true x hx.1 hδ
    (ball_subset_ball (by linarith [(F true).operation.radius_positive]) hb)).trans
      (congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.1)

/-- Successive ordinary and source admissions imply the original
cut-state arguments and the full old transfer identity on an open
independent domain. No old endpoint input-radius guard is introduced.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_undamped_composition_domain_original (whole : U.WholeMiddle) {x : Space a}
    (hx : x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation)) :
    mixedUndampedCompositeArguments (S := S) C U.cut (F true).operation x =
      mixedUndampedMiddleArguments (S := S) C U.cut x ∧
    mixedUndampedRightArguments C U (F true).operation x = mixedUndampedEndpointArguments C U.cut false x ∧
    mixedUndampedCompositeTransfer C U (fun left => (F left).operation) x = K.transfer x := by
  have hk : x ∈ K.domain := hx.1.1.1.1
  have ha := mixedUndampedCompositeArguments_original C U (F true).operation hk
    (mixed_undamped_first_ordinary_value C U F hx.1.1.1 hx.1.1.2)
  have hn : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain := by
    rw [← ha]
    exact hx.1.2
  have hm : mixedUndampedCompositeMiddle C U (F true).operation x =
      K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
    unfold mixedUndampedCompositeMiddle
    rw [ha]
    exact (whole x hk hx.1.1.1.2.le hn).2.1
  have hr : mixedUndampedRightArguments C U (F true).operation x = mixedUndampedEndpointArguments C U.cut false x := by
    unfold mixedUndampedRightArguments mixedUndampedEndpointArguments mixedDampedEndpointArguments
    rw [hm,(mixedEndpointTime_endpoints _).2.2.1]
  have hb : ∀ left, mixedUndampedEndpointArguments C U.cut left x ∈
      ball (F left).operation.center (2*(F left).operation.radius) := by
    intro left
    cases left
    · have hball : mixedUndampedRightArguments C U (F true).operation x ∈
          ball (F false).operation.center (F false).operation.radius := hx.2
      rw [hr] at hball
      exact ball_subset_ball (by linarith [(F false).operation.radius_positive]) hball
    · have hball : mixedUndampedLeftArguments C U.cut x ∈
          ball (F true).operation.center (F true).operation.radius := hx.1.1.2
      rw [mixedUndampedLeftArguments_original C U hk] at hball
      exact ball_subset_ball (by linarith [(F true).operation.radius_positive]) hball
  refine ⟨ha,hr,?_⟩
  unfold mixedUndampedCompositeTransfer
  rw [hr]
  exact (mixed_undamped_ordinary_endpoint_values U whole F x hk hx.1.1.1.2 hn hb).2.1

/-- Original admissions of both actual endpoint tuples place the old
argument in the sequential domain of the same three operations.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixed_undamped_composition_domain_admitted (whole : U.WholeMiddle) {x : Space a}
    (hx : x ∈ mixedUndampedCutDomain C U)
    (hn : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain)
    (hb : ∀ left, mixedUndampedEndpointArguments C U.cut left x ∈
      ball (F left).operation.center (F left).operation.radius) :
    x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation) := by
  have hl : mixedUndampedLeftArguments C U.cut x ∈ ball (F true).operation.center (F true).operation.radius := by
    rw [mixedUndampedLeftArguments_original C U hx.1]
    exact hb true
  have ha := mixedUndampedCompositeArguments_original C U (F true).operation hx.1
    (mixed_undamped_first_ordinary_value C U F hx hl)
  have hm : mixedUndampedCompositeMiddle C U (F true).operation x =
      K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
    unfold mixedUndampedCompositeMiddle
    rw [ha]
    exact (whole x hx.1 hx.2.le hn).2.1
  refine ⟨⟨⟨hx,hl⟩,?_⟩,?_⟩
  · change mixedUndampedCompositeArguments (S := S) C U.cut (F true).operation x ∈ U.source.room.kernel.domain
    rw [ha]
    exact hn
  · change mixedEndpointArguments C _ false x (mixedUndampedCompositeMiddle C U (F true).operation x) ∈
      ball (F false).operation.center (F false).operation.radius
    rw [hm]
    simpa only [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,
      (mixedEndpointTime_endpoints _).2.2.1] using hb false

/-- Every old independent derivative follows from the identity on its
open old domain, before imposing any argument graph tie.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem mixed_undamped_composition_old_jets (whole : U.WholeMiddle) (word : List (Fin a))
    {x : Space a} (hx : x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation)) :
    independentJet word (mixedUndampedCompositeTransfer C U (fun left => (F left).operation)) x =
      independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [(mixedUndampedCompositeDomain_open C U (fun left => (F left).operation)).mem_nhds hx] with y hy
  exact (mixed_undamped_composition_domain_original C U F whole hy).2.2

end Hilbert16.RawPackets
