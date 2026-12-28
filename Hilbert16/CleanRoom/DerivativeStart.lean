import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeFamily
import Hilbert16.CleanRoom.DerivativeSelected
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.ThresholdSelected
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAnchors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Prescribed starts for the retained derivative families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem weaken_start {R Q : PacketRequest m n k b} (h : R.Refines Q)
    (backstep : R.backstep = Q.backstep) {t u : PacketTest F n b Q} {s a : ℝ} (cut : PacketTestStartRestriction t u s a) :
    PacketTestStartRestriction (t.weaken h) (u.weaken h) s a := by
  refine ⟨cut.path,?_,cut.anchor,cut.input,
    (u.weaken_commonStart_of_backstep h backstep).trans cut.start,cut.determination,cut.sideDefining,
    cut.sideWeight,cut.sidePower,cut.epsilon,cut.constant,cut.error,cut.jetOrder,
    cut.polylogPower,cut.bufferPower,cut.rooms,?_,?_,?_⟩
  · exact congrArg (fun o => OrdinaryTest.weaken o h.2.2.2.2.2.2.2.2.1) cut.ordinary
  all_goals
    intro sign j
    rw [u.weaken_room_of_backstep h backstep, t.weaken_room_of_backstep h backstep]
  · exact cut.domains sign j
  · exact cut.collars sign j
  · exact cut.fringes sign j

variable (C : PacketCore Tag F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected source family gives the new starts, without
changing the path, the ordinary function, or the prescribed
angular boundaries. The derivative uses the same restricted
tests. Restore the original numerical comparisons after taking
the derivative overlay. Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:46–77,95–109,356–402`. -/
theorem derivativeDatum_starts :
    CertifiedFamilyStartRestrictions (derivativeDatum C law i).uniform_forward_anchors := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  change CertifiedFamilyStartRestrictions (derivativeMonotoneUniformForwardAnchors D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i))
  intro R S s a cert hs ha hsa
  obtain ⟨⟨Q,U,image,hU⟩,_⟩ := cert
  obtain ⟨eq,prep,joins,ref⟩ := derivative_frame C law i S U image
  have original := derivative_test_eq C law i S U image ref
  have backstep : R.backstep = Q.backstep := by rw [eq]; rfl
  have start (q) : (U.family.test q).geometry.commonStart ≤ s q := by
    have h := hs q
    rw [original] at h
    rwa [(U.family.test q).weaken_commonStart_of_backstep ref backstep] at h
  have anchor (q) : (U.family.test q).workingAnchor ≤ a q := by
    have h := ha q
    rw [original] at h
    exact h
  rw [backstep] at hsa
  obtain ⟨U',hU',later,marks,threshold⟩ :=
    factorDatum_starts C law i Q U s a hU start anchor hsa
  obtain ⟨S',image',growth,numbers⟩ :=
    derivative_selected C law i (S.history 0).request U' hU' eq prep joins
  have tests (q) : PacketTestStartRestriction (S.family.test q) (S'.family.test q) (s q) (a q) := by
    rw [original,derivative_test_eq C law i S' U' image' ref]
    exact weaken_start ref backstep (later q)
  have oldNumbers := numbers.trans threshold
  have forward : ExpressionsKept S.family S'.family := by
    unfold ExpressionsKept
    rw [oldNumbers]
    exact image.2.2
  have reverse : ExpressionsKept S'.family S.family := by
    unfold ExpressionsKept
    rw [oldNumbers]
    exact image.2.1
  let out := StartThreshold.selected S S' tests forward reverse
  refine ⟨out,⟨⟨Q,U',?_,hU'⟩,StartThreshold.selected_growth S S' tests forward reverse growth⟩,
    tests,?_,rfl⟩
  · refine ⟨image'.1,?_,?_⟩
    · change ExpressionsKept U'.family S.family
      unfold ExpressionsKept
      rw [threshold]
      exact image.2.1
    · change ExpressionsKept S.family U'.family
      unfold ExpressionsKept
      rw [threshold]
      exact image.2.2
  · intro q
    exact (derivative_mark_eq C law i S' U' image' q).trans
      ((marks q).trans (derivative_mark_eq C law i S U image q).symm)

#print axioms derivativeDatum_starts

end Hilbert16.CleanRoom.Calculation
