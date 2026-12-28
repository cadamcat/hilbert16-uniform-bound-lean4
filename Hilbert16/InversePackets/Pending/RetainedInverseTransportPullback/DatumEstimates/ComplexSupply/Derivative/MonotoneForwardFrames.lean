import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSourceClosure
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardStates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # Source frames of selected derivative families

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- A selected family and its source family share the first history's overlay
request, prepared refinement and retained joins. The source plans of a later
request agree on their ordinary room when the original input room is kept. -/
theorem rebase_frame (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {R R₀ R' : PacketRequest m n k b}
    (H : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover) rate R)
    (H₀ : SelectedHistoryFamily D.availability rate R₀)
    (hImage : H₀.ImageAlong DerivativeMonotoneHistory.baseHistory H)
    (hLater : LaterRequestExtension R R') :
    let ρ := (H.history 0).request
    let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
    R = (derivativeMonotoneRaised D K ρ).overlay R₀ ∧
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ)).Refines R₀ ∧
      R₀.retainedJoins = ρ.retainedJoins ∧
      (derivativeMonotoneSrc K ρ).Refines (derivativeMonotoneSrc K r'') := by
  let S := H
  let S₀ := H₀
  let ρ : PacketRequest m n k b := (S.history 0).request
  -- the derivative request is the overlay of its first history's derivative request on the base
  have hReq : R = (derivativeMonotoneRaised D K ρ).overlay R₀ := by
    have h0 := S.request 0
    have h1 := hImage.1 0
    have h2 := S₀.request 0
    change ((derivativeMonotoneRaised D K ρ).overlay
      (D.availability.state (DerivativeMonotoneHistory.baseHistory (S.history 0))).request) = R at h0
    rw [h1, h2] at h0
    exact h0.symm
  let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
  have hpr0 : (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ)).Refines R₀ := by
    have h := (S.history 0).prep_refines
    rw [hImage.1 0, S₀.request 0] at h
    exact h
  have hpr0b : (derivativeMonotoneBaseRequest D K ρ).Refines R₀ := by
    rw [← derivativeMonotoneRaisedPrep_eq]
    exact hpr0
  have hjoRho : R₀.retainedJoins = ρ.retainedJoins := by
    have h := (S.history 0).joins_eq
    rw [hImage.1 0, S₀.request 0] at h
    exact h
  -- the source plan of `ρ` refines that of `r''`, and the derivative request `ρ` refines `r''`
  -- the source plan of `ρ` refines the source plan of `r''`
  have hSrcRef : (derivativeMonotoneSrc K ρ).Refines (derivativeMonotoneSrc K r'') := by
    have hLR := hLater
    rw [hReq] at hLR
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := hLR.1
    have hPρ := derivativeMonotonePrepared_controlsLoose K ρ
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ :=
      K.evaluationMap.refines (derivativeMonotoneControlPlan K ρ).working
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivativeMonotoneControlPlan K r'').refines
    refine ⟨fun x hx => h1 (l1 hx), ?_, fun x hx => h3 (l3 hx), fun u hu => h4 u (l4 u hu), ?_, ?_,
      fun t ht => h7 t (l7 t ht), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact l2 (by
        show j ∈ R₀.retainedJoins
        rw [hjoRho]
        exact hj)
    · exact hPρ.minimumSideWeight.symm.le.trans (((le_max_left _ _).trans p5).trans (l5.trans h5))
    · intro j
      exact (l6 j).trans ((p6 j).trans (congrFun hPρ.maximumJoinEpsilon j).le)
    · intro x hx
      have hx1 : x ∈ (K.evaluationMap.prepare (derivativeMonotoneControlPlan K ρ).working).normalizations := by
        rw [hPρ.normalizations]
        exact hx
      exact h8 (l8 (p8 hx1))
    · exact hPρ.jetOrder.trans (p9.trans (l9.trans h9))
    · exact hPρ.taylorOrder.trans (p10.trans (l10.trans h10))
    · exact (le_of_eq hPρ.backstep.symm).trans (p11.trans (l11.trans h11))
    · exact fun x hx => hx
    · exact fun x hx => hx
    · intro U hU
      exact h14 U (l14 U (p14 U (q14 U hU)))
  exact ⟨hReq, hpr0, hjoRho, hSrcRef⟩

end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
