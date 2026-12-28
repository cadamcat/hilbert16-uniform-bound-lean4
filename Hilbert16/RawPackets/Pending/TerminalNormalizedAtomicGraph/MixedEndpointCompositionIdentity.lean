import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Exact full mixed identities and every old independent jet -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  (R : MixedBoundedWFieldRoom S v ξ) (Q : MixedIntegerSource R N)

def MixedEndpointRealizes (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) : Prop :=
  ∀ left : Bool, ∀ x ∈ K.domain, A ≤ N.clock (C.layout x).1 →
    mixedStripOrdinaryArguments C N A left x ∈ ball (op left).center (op left).radius →
    (op left).value (mixedStripOrdinaryArguments C N A left x) =
      K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 1)

variable (A : ℝ) (hA : 0 < A) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
  (hop : MixedEndpointRealizes C N A op)
  (hmiddle : ∀ x ∈ mixedIntegerCommonDomain C R N Q A,
    mixedIntegerGaugeInverse S (C.layout x).2.1 v (1-A/N.clock (C.layout x).1)
      (Q.room.kernel.transfer (mixedIntegerArguments C R N A x)) =
        K.solution x (1-A/N.clock (C.layout x).1))

include hA hop hmiddle

/-- The sequential independent admissions give the ORIGINAL middle
domain and BOTH original endpoint arguments. The resulting formula is an
identity of the full original transfer on that open independent domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixed_integer_composition_domain_original {x : Space a}
    (hx : x ∈ mixedIntegerCompositeDomain C N R Q A op) :
    x ∈ mixedIntegerCommonDomain C R N Q A ∧
    (∀ left : Bool, mixedStripOrdinaryArguments C N A left x ∈ ball (op left).center (op left).radius) ∧
    mixedIntegerCompositeArguments C N R A (op true) x = mixedIntegerArguments C R N A x ∧
    mixedRightOperationArguments C N R Q A (op true) x = mixedStripOrdinaryArguments C N A false x ∧
    K.transfer x = mixedIntegerCompositeTransfer C N R Q A op x := by
  have hk : x ∈ K.domain := hx.1.1.1.1
  have hcut : A ≤ N.clock (C.layout x).1 := by linarith [hx.1.1.1.2]
  have hbL : mixedStripOrdinaryArguments C N A true x ∈ ball (op true).center (op true).radius := by
    rw [← mixedLeftOperationArguments_original C N A x hk]
    exact hx.1.1.2
  have hleft := hop true x hk hcut hbL
  have ha := mixedIntegerCompositeArguments_original C N R A (op true) x hk hleft
  have hc : x ∈ mixedIntegerCommonDomain C R N Q A := by
    refine ⟨hx.1.1.1,?_⟩
    change mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain
    rw [← ha]
    exact hx.1.2
  have hm : mixedIntegerCompositeMiddle C N R Q A (op true) x =
      K.solution x (1-A/N.clock (C.layout x).1) := by
    unfold mixedIntegerCompositeMiddle
    rw [ha]
    exact hmiddle x hc
  have hr : mixedRightOperationArguments C N R Q A (op true) x = mixedStripOrdinaryArguments C N A false x := by
    unfold mixedRightOperationArguments
    rw [hm]
    exact mixedRightOperationArguments_original C N A x
  have hbR : mixedStripOrdinaryArguments C N A false x ∈ ball (op false).center (op false).radius := by
    rw [← hr]
    exact hx.2
  refine ⟨hc,?_,mixed_integer_endpoint_composition C N R Q A op x hk hleft
    (hop false x hk hcut hbR) (hmiddle x hc)⟩
  intro left
  cases left
  · exact hbR
  · exact hbL

theorem mixed_integer_composition_domain_admitted {x : Space a}
    (hx : x ∈ mixedIntegerCommonDomain C R N Q A)
    (hballs : ∀ left : Bool, mixedStripOrdinaryArguments C N A left x ∈
      ball (op left).center (op left).radius) : x ∈ mixedIntegerCompositeDomain C N R Q A op := by
  have hcut : A ≤ N.clock (C.layout x).1 := by linarith [hx.1.2]
  obtain ⟨ha,hr,_⟩ := mixed_integer_endpoint_composition C N R Q A op x hx.1.1
    (hop true x hx.1.1 hcut (hballs true)) (hop false x hx.1.1 hcut (hballs false)) (hmiddle x hx)
  refine ⟨⟨⟨hx.1,?_⟩,?_⟩,?_⟩
  · change mixedLeftOperationArguments C N A x ∈ ball (op true).center (op true).radius
    rw [mixedLeftOperationArguments_original C N A x hx.1.1]
    exact hballs true
  · change mixedIntegerCompositeArguments C N R A (op true) x ∈ Q.room.kernel.domain
    rw [ha]
    exact hx.2
  · change mixedRightOperationArguments C N R Q A (op true) x ∈ ball (op false).center (op false).radius
    rw [hr]
    exact hballs false

/-- Every word of old independent derivatives follows from the SAME
full composition on an open old neighborhood. No graph tie is imposed
before taking these derivatives.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixed_integer_composition_old_jets (word : List (Fin a)) {x : Space a}
    (hx : x ∈ mixedIntegerCompositeDomain C N R Q A op) :
    independentJet word (mixedIntegerCompositeTransfer C N R Q A op) x = independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [(mixedIntegerCompositeDomain_open C N R Q A op).mem_nhds hx] with y hy
  exact (mixed_integer_composition_domain_original C N R Q A hA op hop hmiddle hy).2.2.2.2.symm

end Hilbert16.RawPackets
