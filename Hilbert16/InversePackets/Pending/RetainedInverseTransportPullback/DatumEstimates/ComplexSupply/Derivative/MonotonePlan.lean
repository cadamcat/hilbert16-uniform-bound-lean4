import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.RaisedOverlay
/-!
# Plans of the derivative core

The plan of a request overlays the source plan of the derivative core (source
truncations of the derivative tree, every child and background child use, the
own-band uses) on the packet's plan of the prepared request with the side weight
raised to the derivative's side need. Its background truncations are the
packet's planned ones, whose terms are source terms. Responses, histories and
anchor families are those of the packet, evaluated along the derivative's
loose evaluation map; the derivative's transitions keep the source truncations.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,245–313,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The source plan of a request for the derivative core. -/
def derivativeMonotoneControlPlan (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    PlannedPacketRequest K.core R :=
  (derivativeMonotoneSourcePlan K.core R).toPlannedPacketRequest

/-- The packet's request behind a derivative request: the preparation of the source plan's
working request, with the side weight raised to the derivative's side need at the packet's
growth bound. -/
def derivativeMonotoneBaseRequest (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (K.evaluationMap.prepare (derivativeMonotoneControlPlan K R).working).raiseSideWeight
    (K.evaluationMap.sideNeed (derivativeMonotoneControlPlan K R).working
      (D.uniform_forward_anchors.growthBound
        (K.evaluationMap.prepare (derivativeMonotoneControlPlan K R).working)))

theorem derivativeMonotoneBase_refines (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    (derivativeMonotoneControlPlan K R).working.Refines (D.plan (derivativeMonotoneBaseRequest D K R)).working :=
  (K.evaluationMap.refines _).trans
    ((PacketRequest.growthExtension_raiseSideWeight _ _).refines.trans (D.plan _).refines)

theorem derivativeMonotonePrepared_controlsLoose (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    RequestControlsLoose (K.evaluationMap.prepare (derivativeMonotoneControlPlan K R).working) R :=
  (K.evaluationMap.controlsLoose _).trans
    (.of_controlsSame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- The plan of a derivative request. -/
def derivativeMonotonePlan (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PlannedPacketRequest K.core R :=
  { overlayBasePlan (derivativeMonotoneControlPlan K R) (D.plan (derivativeMonotoneBaseRequest D K R))
      (derivativeMonotoneBase_refines D K R) (derivativeMonotonePrepared_controlsLoose K R).angularBufferPowers
      (derivativeMonotonePrepared_controlsLoose K R).safeIntervalLength
      (derivativeMonotonePrepared_controlsLoose K R).collarWindowConstant with
    backgroundTruncation := fun l sign j t ht matchAt =>
      truncationOfTreeEq (congrArg (fun A => (A l).tree) K.restriction.backgroundAtlas.symm)
        ((D.plan (derivativeMonotoneBaseRequest D K R)).backgroundTruncation l sign j t
          ((derivativeMonotoneBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt)
    backgroundTruncation_terms := fun l sign j t ht matchAt =>
      (D.plan (derivativeMonotoneBaseRequest D K R)).backgroundTruncation_terms l sign j t
        ((derivativeMonotoneBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt
    background_child_use := fun l sign j t ht matchAt a ha => by
      have h₁ := Hilbert16.OrdinaryPacketPackages.plannedBackgroundTerm_mem_source (D.plan (derivativeMonotoneBaseRequest D K R)) l sign j t
        ((derivativeMonotoneBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt
        ((D.plan (derivativeMonotoneBaseRequest D K R)).backgroundTruncation_terms l sign j t
          ((derivativeMonotoneBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt) ha
      have h₂ : a ∈ (sourcePrefixTruncation (K.core.backgroundAtlas l).tree sign j 0
          t.budget).terms := by
        rw [K.restriction.backgroundAtlas]
        exact h₁
      exact (derivativeMonotoneControlPlan K R).background_child_use l sign j t ht matchAt a h₂ }

/-- The growth bound of the derivative's anchor families: the evaluation map's transport of
the packet's growth bound at the prepared request. -/
def derivativeMonotoneGrowthBound (D : PacketData C) (K : DerivativeConstruction C S slot)
    (L : PacketRequest m n k b) : ℝ :=
  K.evaluationMap.growthTransport L
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L))

/-- Real ordinary arguments of a derivative plan lie in the derivative's ordinary domain. -/
theorem derivativeMonotonePlan_ordinaryRoom (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (derivativeMonotonePlan D K R).working.ordinary.larger) :
    t ∈ K.core.ordinaryDomain := by
  rcases derivativeMonotoneBase_refines D K R with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_large, _⟩
  exact (derivativeMonotoneSourcePlan K.core R).ordinary_source t (h_large ht)

/-- Monotone source preparation compares the paying requests after the
output plan's side weight is paid. No monotonicity of the datum's growth
constant is needed. -/
theorem derivativeMonotoneBase_refines_of_plan_weight (D : PacketData C)
    (K : DerivativeConstruction C S slot) {R Q : PacketRequest m n k b}
    (h : R.Refines Q)
    (hweight : (derivativeMonotonePlan D K R).working.minimumSideWeight ≤
      Q.minimumSideWeight) :
    (derivativeMonotoneBaseRequest D K R).Refines
      (derivativeMonotoneBaseRequest D K Q) := by
  have hsrc := derivativeMonotoneSourcePlan_refines K.core h
  have hprep := K.evaluationMap.prepare_roomFit.prepare_refines _ _ hsrc
  have hQB : Q.Refines (derivativeMonotoneBaseRequest D K Q) :=
    (derivativeMonotoneControlPlan K Q).refines.trans
      ((K.evaluationMap.refines _).trans
        (PacketRequest.growthExtension_raiseSideWeight _ _).refines)
  have hpay : (derivativeMonotoneBaseRequest D K R).minimumSideWeight ≤
      (derivativeMonotoneBaseRequest D K Q).minimumSideWeight :=
    ((D.plan _).refines.2.2.2.2.1.trans hweight).trans hQB.2.2.2.2.1
  rcases hprep with ⟨hl, hj, hd, hu, _, he, ht, hn, hjet, htaylor, hback, hs, hlarge, hreq⟩
  exact ⟨hl, hj, hd, hu, hpay, he, ht, hn, hjet, htaylor, hback, hs, hlarge, hreq⟩

end Hilbert16.InversePackets.DatumEstimates
