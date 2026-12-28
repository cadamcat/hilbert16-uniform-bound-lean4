import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Base selections underlying displayed monomial histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages.MonomialStart

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The history projection identifies all member tests and lifts with those
of the certified base selection. Its merged request retains the base backstep.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–354. -/
theorem sourceFamily
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (S : SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant R)
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Q)
    (hImage : S0.ImageAlong DisplayedHistory.baseHistory S) :
    ∃ (href : R.Refines Q) (hTaylor : R.taylorOrder = Q.taylorOrder),
      R.backstep = Q.backstep ∧
      (∀ q, S.family.test q = (S0.family.weaken href hTaylor).test q) ∧
      ∀ q, (S.evaluation q).lift = (S0.evaluation q).lift := by
  have hbaseReq : ∀ q, (D.availability.state (S.history q).baseHistory).request = Q := by
    intro q
    rw [hImage.1 q, S0.request q]
  have hsrc : (displayedSourceRequest F C γ scaleCoeff scaleRep (S.history 0).request).Refines Q := by
    rw [← hbaseReq 0]
    exact (S.history 0).source_refines
  have href : R.Refines Q := by
    rw [← S.request 0]
    change (displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request
      (D.availability.state (S.history 0).baseHistory).request).Refines Q
    rw [hbaseReq 0]
    exact displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep _ Q hsrc
  have hTaylor : R.taylorOrder = Q.taylorOrder := by
    rw [← S.request 0]
    change (D.availability.state (S.history 0).baseHistory).request.taylorOrder = _
    rw [hbaseReq 0]
  have hback : R.backstep = Q.backstep := by
    rw [← S.request 0]
    change (D.availability.state (S.history 0).baseHistory).request.backstep = _
    rw [hbaseReq 0]
  refine ⟨href, hTaylor, hback, fun q => ?_, fun q => ?_⟩
  · apply eq_of_heq
    apply (S.tests q).symm.trans
    exact packetTest_weaken_heq (hbaseReq q) (S.request q)
      (by rw [hImage.1 q]; exact S0.tests q)
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
        (S.history q).request (D.availability.state (S.history q).baseHistory).request
        (S.history q).source_refines) href
  · apply (S.lifts q).symm.trans
    change ((D.availability.state (S.history q).baseHistory).evaluation ()).lift = _
    rw [hImage.1 q]
    exact S0.lifts q

/-- Replace only the base member of a displayed history at the same request.
The availability supplies the growth on that actual new member state.
Source: 03-separation.tex:108–112; 04-calculus.tex:288–354. -/
def replaceHistory
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (h : DisplayedHistory C D γ scaleCoeff scaleRep) (base : D.availability.History)
    (same : (D.availability.state base).request =
      (D.availability.state h.baseHistory).request) :
    DisplayedHistory C D γ scaleCoeff scaleRep where
  request := h.request
  baseHistory := base
  source_refines := by rw [same]; exact h.source_refines
  joins_eq := by rw [same]; exact h.joins_eq
  growth := states base _ (by rw [same]; exact h.source_refines)
  side := by rw [same]; exact h.side

end Hilbert16.EliminationCenterPackages.MonomialStart
