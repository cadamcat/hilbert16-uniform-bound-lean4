import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAnchors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardFrames
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSourceClosure
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSourceRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardStates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSuccessors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.Retest.FormalArray
/-! # Rebase a derivative family inside its original angular domains -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.LocalElimination Hilbert16.IndependentDerivatives
open Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- Use the frame and request calculation of the regular derivative
rebase, choosing the source family with its original room inclusion.
The derivative overlay only drops finite demands. The full angular
domain of every evaluation is that of its selected source history.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:46–77,95–109,356–402`. -/
theorem derivativeDatum_rebase :
    CertifiedFamilyRebaseDomains (derivativeDatum C law i).uniform_forward_anchors := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  change CertifiedFamilyRebaseDomains (derivativeMonotoneUniformForwardAnchors D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i))
  intro R S hS R' hLater hHeld hVal hFit _
  rcases hS with ⟨⟨R₀, S₀, hImage, hCert⟩, _hGrowthS⟩
  let ρ := (S.history 0).request
  let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
  let Rb := (derivativeMonotoneNextRequest D K R₀ r'').withRoom R'.ordinary
  obtain ⟨hReq, hpr0, hjoRho, hSrcRef⟩ := rebase_frame D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S S₀ hImage hLater
  obtain ⟨hLaterB, hFitB, hGE, hGEprep, values⟩ :=
    rebase_source_setup D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S S₀ hImage hLater hFit
  have hValB := values hVal
  have hHeldB : HeldDemandsKept R₀ Rb := rebase_source_held D K (derivative_prepared_words C law i)
    (derivative_prepared_coverage C law i) S S₀ hImage hLater hHeld
  have hBackgroundB : BackgroundRoomFits C (R₀.withRoom Rb.ordinary) Rb :=
    D.uniform_forward_anchors.certified_background_later R₀ S₀ hCert Rb hLaterB hHeldB hFitB
  obtain ⟨R₂, hRef₂, hLater₂, hFit₂, hJoins₂, hCollar₂, minShift, hmin, hback₂, hFam₂⟩ :=
    factorDatum_rebase C law i R₀ S₀ hCert Rb hLaterB hHeldB hValB hFitB hBackgroundB
  have hRbJoins : Rb.retainedJoins = r''.retainedJoins :=
    (derivativeMonotonePrepared_controlsLoose K r'').retainedJoins
  have hjo : R₂.retainedJoins = r''.retainedJoins := hJoins₂.trans hRbJoins
  have hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K r'')
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))) ≤
      (derivativeMonotoneRaised D K r'').minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivativeMonotoneSrc K r'').raiseSideWeight _) _ ≤
      max (derivativeMonotoneSrc K r'').minimumSideWeight _
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hRefOut : R'.Refines ((derivativeMonotoneRaised D K r'').overlay R₂) := by
    have hP := derivativeMonotonePrepared_controlsLoose K r''
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hRef₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivativeMonotoneControlPlan K r'').refines
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivativeMonotoneControlPlan K r'').working
    have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
    refine ⟨h1, ?_, h3, h4, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show R'.retainedJoins ⊆ R₂.retainedJoins
      rw [hJoins₂, hRbJoins]
    · exact ((h5.trans g5).trans (le_max_left _ _)).trans a5
    · intro j
      exact (a6 j).trans (congrFun hP.maximumJoinEpsilon j).le
    · intro x hx
      exact a8 (by
        show x ∈ (K.evaluationMap.prepare (derivativeMonotoneControlPlan K r'').working).normalizations
        rw [hP.normalizations]
        exact hx)
    · exact hP.jetOrder.trans a9
    · exact hP.taylorOrder.trans a10
    · exact (le_of_eq hP.backstep.symm).trans a11
    · show R₂.ordinary.smaller ⊆ R'.ordinary.smaller
      exact a12
    · show R₂.ordinary.larger ⊆ R'.ordinary.larger
      exact a13
    · intro U hU
      exact a14 U (List.mem_append_right _ (g14 U (h14 U hU)))
  have hLaterOut : LaterRequestExtension R ((derivativeMonotoneRaised D K r'').overlay R₂) := by
    have hLR := hLater
    rw [hReq] at hLR ⊢
    obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, le2, le3, le4, le5,
      le6, old⟩ := hLR
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5,
      oe6, _⟩ := hLater₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivativeMonotoneControlPlan K r'').refines
    exact ⟨⟨fun x hx => h1 (l1 hx), o2, fun x hx => h3 (l3 hx), fun u hu => h4 u (l4 u hu), o5, o6,
      fun t ht => h7 t (l7 t ht), o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5, oe6, old⟩
  have hFitOut : OrdinaryRoomFits K.core (R.withRoom R'.ordinary)
      ((derivativeMonotoneRaised D K r'').overlay R₂) := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ (R.withRoom R'.ordinary) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl) (by rw [hReq]; rfl)
    refine sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu
      (R.withRoom R'.ordinary) R' ((derivativeMonotoneRaised D K r'').overlay R₂) hcl.1 hcl.2 hFit rfl rfl rfl ?_
    intro U hU hnot
    have hnot0 : U ∉ R₀.ordinaryDomainRequirements := by
      rw [hReq] at hnot
      exact hnot
    have hclos := hFit₂.2.1 U hU hnot0
    change closure R'.ordinary.larger ⊆ U
    exact hclos
  have hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).Refines R₂ :=
    hGEprep.refines.trans hRef₂
  refine ⟨(derivativeMonotoneRaised D K r'').overlay R₂, hRefOut, hLaterOut, hFitOut, ?_, ?_, minShift, hmin,
    ?_, ?_⟩
  · exact hJoins₂.trans hRbJoins
  · exact ((derivativeMonotonePrepared_controlsLoose K r'').collarWindowConstant).symm.le.trans
      (le_trans le_rfl hCollar₂)
  · rw [hReq]
    exact hback₂
  · intro shift hshift
    obtain ⟨S₂, hExact₂, hFloor₂, hSucc₂, hExpr₂, hClock₂, hPhase₂, hCert₂, hGrowth₂, inside₂⟩ :=
      hFam₂ shift hshift
    have hgrF : PacketLabelGrowth S₂.family S₂.evaluation
        (K.evaluationMap.prepare (derivativeMonotoneRaised D K r''))
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))) := by
      rw [derivativeMonotoneRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight (hGrowth₂ _ hGE).1
    have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₂.history q)).family
        (D.availability.state (S₂.history q)).evaluation
        (K.evaluationMap.prepare (derivativeMonotoneRaised D K r''))
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))) := by
      intro q
      rw [derivativeMonotoneRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight ((hGrowth₂ _ hGE).2 q)
    let S' := derivFamilyOf D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S₂ hpr hjo hgr hgrF hside
    have hImg : S₂.ImageAlong DerivativeMonotoneHistory.baseHistory S' :=
      ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
    have hitemsR'' : ∀ {L : PacketRequest m n k b}, L.GrowthExtension ((derivativeMonotoneRaised D K r'').overlay R₂) →
        L.labels ⊆ (derivativeMonotoneRaised D K r'').labels ∧
          (∀ u ∈ L.domainUses, u ∈ (derivativeMonotoneRaised D K r'').domainUses) ∧
          (∀ t ∈ L.transitions, t ∈ (derivativeMonotoneRaised D K r'').transitions) ∧
          L.derivatives ⊆ (derivativeMonotoneRaised D K r'').derivatives := by
      intro L hL
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact ⟨hl, hu, ht, hd⟩
    have hOv := PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines (derivativeMonotoneRaised D K r'')).trans hpr)
    have floor : S'.StartFloor := by
      have starts (q : ℕ) : (S'.family.test q).geometry.commonStart =
          (S₂.family.test q).geometry.commonStart :=
        (S₂.family.test q).weaken_commonStart_of_backstep hOv rfl
      unfold SelectedHistoryFamily.StartFloor
      simp only [starts]
      exact hFloor₂
    have phase : UniformHorizontalPhase S'.family := by
      obtain ⟨c, U, paid⟩ := hPhase₂
      exact ⟨c, U, fun i sign j z hz hu => paid i sign j z
        ((S₂.family.test i).weaken_domain_subset hOv hz) hu⟩
    refine ⟨S', ?_, floor, ?_, ?_, hClock₂, phase,
      ⟨⟨R₂, S₂, hImg, hCert₂⟩, ?_⟩, ?_, ?_⟩
    · exact derivFamilyOf_exact D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S₂ hpr hjo hgr hgrF hside hExact₂
    · exact derivFamilyOf_successor D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) S S₀ hImage
        (by rw [hReq]; rfl) S₂ hpr hjo hgr hgrF hside shift hSucc₂
    · intro e he
      obtain ⟨e₀, he₀, heEq₀⟩ := hImage.2.2 e he
      obtain ⟨t, ht, htEq⟩ := hExpr₂ e₀ he₀
      exact ⟨t, ht, heEq₀.trans htEq⟩
    · intro L hL
      rcases hitemsR'' hL with ⟨hl, hu, ht, hd⟩
      exact derivOverlay_labelGrowth D K S₂ hpr hGEprep hGrowth₂ hl hu ht hd
    · intro L hL
      rcases growthExtension_items_raised D K hL with ⟨hl, hu, ht, hd⟩
      refine ⟨derivOverlay_labelGrowth D K S₂ hpr hGEprep hGrowth₂ hl hu ht hd, ?_⟩
      intro q
      exact derivHistory_state_growth D K (S'.history q) hGEprep
        (fun L' hL' => (hGrowth₂ L' hL').2 q) hl hu ht hd
    · intro q sign j
      have old := S.tests q
      have base := S₀.tests q
      have same : (S.history q).baseHistory = S₀.history q := hImage.1 q
      have hRbase : (D.availability.state (S.history q).baseHistory).request = R₀ := by
        rw [same]
        exact S₀.request q
      have baseTest : HEq ((D.availability.state (S.history q).baseHistory).family.test ())
          (S₀.family.test q) := by
        rw [same]
        exact base
      have src := cast_family_test
        ((D.availability.state (S.history q).baseHistory).family) (S₀.family.test q)
        hRbase baseTest
      have out := cast_family_test
        (((derivativeMonotoneAvailability D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i)).state (S.history q)).family)
        (S.family.test q) (S.request q) old
      rw [← out, ← cast_test_room_domain _ (S.request q) sign j,
        derivState_room_domain D K (derivative_prepared_words C law i) (derivative_prepared_coverage C law i) (S.history q) sign j,
        cast_test_room_domain _ hRbase sign j, src]
      exact fun _ hz => inside₂ q sign j ((S₂.family.test q).weaken_domain_subset hOv hz)

#print axioms derivativeDatum_rebase

end Hilbert16.CleanRoom.Calculation
