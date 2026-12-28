import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeFamily
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # A selected derivative family over a selected source -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected source family need not be an anchor production.
Its certificate supplies the needed label growth for every finite
list of demands contained in its request. Keep the very same
tests and the histories projecting to the selected source.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:95–109,245–313,356–402`. -/
theorem derivative_selected {R Q : PacketRequest m n k b}
    (ρ : PacketRequest m n k b)
    (U : SelectedHistoryFamily (factorDatum C law i).availability
      (factorDatum C law i).uniform_forward_anchors.rateConstant Q)
    (cert : (factorDatum C law i).uniform_forward_anchors.certified Q U)
    (eq : R = (derivativeMonotoneRaised (factorDatum C law i)
      (derivativeConstruction C law i) ρ).overlay Q)
    (prep : ((derivativeConstruction C law i).evaluationMap.prepare
      (derivativeMonotoneRaised (factorDatum C law i) (derivativeConstruction C law i) ρ)).Refines Q)
    (joins : Q.retainedJoins = ρ.retainedJoins) :
    ∃ S : SelectedHistoryFamily (derivativeDatum C law i).availability
      (derivativeDatum C law i).uniform_forward_anchors.rateConstant R,
      U.ImageAlong DerivativeMonotoneHistory.baseHistory S ∧
      S.LabelGrowth (derivativeDatum C law i).uniform_forward_anchors.growthBound ∧
      S.family.threshold = U.family.threshold := by
  subst R
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let M := K.evaluationMap
  let r := derivativeMonotoneRaised D K ρ
  let small := M.prepare (derivativeMonotoneSrc K ρ)
  have pay : (M.prepare r).GrowthExtension (M.prepare r) := PacketRequest.GrowthExtension.refl _
  have growth : U.GrowthAt (M.prepare r) D.uniform_forward_anchors.growthBound := by
    intro L h
    have le := h.refines.trans prep
    refine ⟨source_label_growth C law i U (D.uniform_forward_anchors.certified_growth Q U cert)
      L le,fun q => ?_⟩
    exact factorDatum_growth C law i (U.history q) L (le.trans (by rw [U.request q]; exact Q.refines_refl))
  have side : M.sideNeed r (D.uniform_forward_anchors.growthBound small) ≤ r.minimumSideWeight := by
    change M.sideNeed ((derivativeMonotoneSrc K ρ).raiseSideWeight _) _ ≤
      max (derivativeMonotoneSrc K ρ).minimumSideWeight _
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have raised : small.GrowthExtension (M.prepare r) := by
    change small.GrowthExtension (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ))
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketRequest.growthExtension_raiseSideWeight _ _
  have state (q : ℕ) : PacketLabelGrowth (D.availability.state (U.history q)).family
      (D.availability.state (U.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ))
      (D.uniform_forward_anchors.growthBound small) := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight ((growth small raised).2 q)
  have old : PacketLabelGrowth U.family U.evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ))
      (D.uniform_forward_anchors.growthBound small) := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight (growth small raised).1
  let V := derivFamilyOf D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) U prep joins state old side
  refine ⟨V,⟨fun _ => rfl,fun x hx => ⟨x,hx,rfl⟩,fun x hx => ⟨x,hx,rfl⟩⟩,?_,rfl⟩
  intro L h
  have incl := h.refines
  exact derivOverlay_labelGrowth D K U prep pay growth (L := L) incl.1 incl.2.2.2.1
    incl.2.2.2.2.2.2.1 incl.2.2.1

#print axioms derivative_selected

end Hilbert16.CleanRoom.Calculation
