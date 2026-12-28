import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardFrames
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSourceClosure
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardStates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHeldPreparation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.Retest.FormalArray
/-! # Source rebase preparation for monotone derivative histories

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

/-- The later source request keeps the output ordinary room. The prepared
source request fits this room, and the source family retains its values there. -/
theorem rebase_source_setup (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {R R₀ R' : PacketRequest m n k b}
    (H : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover) rate R)
    (H₀ : SelectedHistoryFamily D.availability rate R₀)
    (hImage : H₀.ImageAlong DerivativeMonotoneHistory.baseHistory H)
    (hLater : LaterRequestExtension R R')
    (hFit : OrdinaryRoomFits K.core (R.withRoom R'.ordinary) R') :
    let ρ := (H.history 0).request
    let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
    let Rb := (derivativeMonotoneNextRequest D K R₀ r'').withRoom R'.ordinary
    LaterRequestExtension R₀ Rb ∧
      OrdinaryRoomFits C (R₀.withRoom R'.ordinary) Rb ∧
      (K.evaluationMap.prepare (derivativeMonotoneSrc K r'')).GrowthExtension Rb ∧
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).GrowthExtension Rb ∧
      ((∀ q sign (j : Fin m) z, z ∈ ((H.family.test q).geometry.room sign j).domain →
        (H.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
      ∀ q sign (j : Fin m) z, z ∈ ((H₀.family.test q).geometry.room sign j).domain →
        (H₀.family.test q).ordinary.value z ∈ Rb.ordinary.larger) := by
  let S := H
  let S₀ := H₀
  let ρ := (S.history 0).request
  let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
  let Rb := (derivativeMonotoneNextRequest D K R₀ r'').withRoom R'.ordinary
  obtain ⟨hReq, hpr0, hjoRho, hSrcRef⟩ := rebase_frame D K reads hcover H H₀ hImage hLater
  have hpr0b : (derivativeMonotoneBaseRequest D K ρ).Refines R₀ := by
    rw [← derivativeMonotoneRaisedPrep_eq]
    exact hpr0
  have hLaterB : LaterRequestExtension R₀ Rb := by
    have hL := hLater
    rw [hReq] at hL
    obtain ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩, hEps, hAng, hSafe,
      hCollar, hNorm, old⟩ := hL
    have hP := derivativeMonotonePrepared_controlsLoose K r''
    refine ⟨⟨Finset.subset_union_left, ?_, Finset.subset_union_left,
      fun u hu' => List.mem_append_left _ hu', ?_, ?_,
      fun t ht' => List.mem_append_left _ ht', ?_, ?_, ?_, ?_, hs, hg,
      fun U hU => List.mem_append_left _ hU⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ (K.evaluationMap.prepare (derivativeMonotoneControlPlan K r'').working).retainedJoins
      rw [hP.retainedJoins]
      exact hj hx
    · exact hw.trans (le_max_of_le_left (le_of_eq hP.minimumSideWeight.symm))
    · intro j
      exact (congrFun hP.maximumJoinEpsilon j).le.trans (he j)
    · exact hn.trans (le_of_eq (congrArg id hP.normalizations.symm))
    · exact hjet.trans hP.jetOrder
    · exact hT.trans hP.taylorOrder
    · exact hb.trans (le_of_eq hP.backstep.symm)
    · intro j hjR
      exact (hEps j hjR).trans (congrFun hP.maximumJoinEpsilon j).ge
    · intro p hp
      change p ∈ (K.evaluationMap.prepare (derivativeMonotoneControlPlan K r'').working).angularBufferPowers
      rw [hP.angularBufferPowers]
      exact hAng p hp
    · exact (le_of_eq hP.safeIntervalLength).trans hSafe
    · exact hCollar.trans (le_of_eq hP.collarWindowConstant.symm)
    · intro r hr hnot j hj' l hlj
      change r ∈ (K.evaluationMap.prepare (derivativeMonotoneControlPlan K r'').working).normalizations at hr
      rw [hP.normalizations] at hr
      exact hNorm r hr hnot j hj' l hlj
    · intro t ht hj
      rcases List.mem_append.mp ht with kept | fresh
      · exact kept
      obtain ⟨u, hu, eq, use⟩ := K.evaluationMap.prepare_transitions
        (derivativeMonotoneSrc K r'') (derivativeMonotoneRaised D K ρ) t fresh
      exact hpr0.2.2.2.2.2.2.1 t (use (old u hu (eq.symm ▸ hj)))
  have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
  have hRoomSub : R'.ordinary.smaller ⊆ R₀.ordinary.smaller ∧
      R'.ordinary.larger ⊆ R₀.ordinary.larger := by
    have hL := hLater
    rw [hReq] at hL
    rcases hL.1 with ⟨-, -, -, -, -, -, -, -, -, -, -, hs, hg, -⟩
    exact ⟨hs, hg⟩
  have hR0R' : R₀.minimumSideWeight ≤ R'.minimumSideWeight := by
    have hL := hLater
    rw [hReq] at hL
    exact hL.1.2.2.2.2.1
  have hsrMsw : R₀.minimumSideWeight ≤ (derivativeMonotoneSrc K r'').minimumSideWeight :=
    hR0R'.trans (derivativeMonotoneControlPlan K r'').refines.2.2.2.2.1
  have hdρ : derivativeMonotoneRaise D K ρ ≤ R₀.minimumSideWeight := by
    have h := (K.evaluationMap.refines (derivativeMonotoneRaised D K ρ)).2.2.2.2.1.trans hpr0.2.2.2.2.1
    exact (le_max_right _ _).trans h
  have hRhoRho : (derivativeMonotoneRaised D K ρ).Refines (derivativeMonotoneRaised D K r'') := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hSrcRef
    refine ⟨s1, s2, s3, s4, ?_, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩
    exact max_le (s5.trans (le_max_left _ _)) (hdρ.trans (hsrMsw.trans (le_max_left _ _)))
  have hprRoom : (K.evaluationMap.prepare (derivativeMonotoneRaised D K ρ)).Refines
      (R₀.withRoom R'.ordinary) := by
    rcases hpr0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
      hRoomSub.1.trans a12, hRoomSub.2.trans a13, a14⟩
  have hFitRaised : OrdinaryRoomFits K.core (R.withRoom R'.ordinary) (derivativeMonotoneRaised D K r'') := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ (R.withRoom R'.ordinary) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl) (by rw [hReq]; rfl)
    exact sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu
      (R.withRoom R'.ordinary) R' (derivativeMonotoneRaised D K r'') hcl.1 hcl.2 hFit rfl rfl rfl
      (fun U hU hnot => hFit.2.1 U hU hnot)
  have hFitBout : OrdinaryRoomFits C (R₀.withRoom R'.ordinary)
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')) :=
    K.roomFit.prepare_roomFits (derivativeMonotoneRaised D K ρ) (derivativeMonotoneRaised D K r'')
      (R₀.withRoom R'.ordinary) hRhoRho
      (by
        have hOv : (derivativeMonotoneRaised D K ρ).overlay (R₀.withRoom R'.ordinary) =
            (((derivativeMonotoneRaised D K ρ).overlay R₀).withRoom R'.ordinary) := rfl
        rw [hOv, ← hReq]
        exact hFitRaised) hprRoom
  have hFitB : OrdinaryRoomFits C (R₀.withRoom R'.ordinary) Rb := by
    rw [derivativeMonotoneRaisedPrep_eq] at hFitBout
    refine fits_of_new_subset hFitBout ?_ ?_ ?_ ?_
    · intro x hx hnot
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hnot
      · exact h
    · intro t ht hnot
      rcases List.mem_append.mp ht with h | h
      · exact absurd h hnot
      · exact h
    · intro u hu hnot
      rcases List.mem_append.mp hu with h | h
      · exact absurd h hnot
      · exact h
    · intro U hU hnot
      rcases List.mem_append.mp hU with h | h
      · exact absurd h hnot
      · exact h
  have hRhoQ : ((derivativeMonotoneSrc K ρ).raiseSideWeight (derivativeMonotoneRaise D K r'')).Refines
      (derivativeMonotoneRaised D K r'') :=
    refines_raise_copy hSrcRef (derivativeMonotoneRaise D K r'')
  -- the room of `r''` contains the base room of `R₀`, through the preparation of `ρ`
  have hV : R₀.ordinary.larger ⊆ (derivativeMonotoneRaised D K r'').ordinary.larger := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivativeMonotoneRaised D K ρ)
    exact e13.trans g13
  have hW : R₀.ordinary.smaller ⊆ (derivativeMonotoneRaised D K r'').ordinary.smaller := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivativeMonotoneRaised D K ρ)
    exact e12.trans g12
  have hWV : R₀.ordinary.smaller ⊆ R₀.ordinary.larger :=
    subset_closure.trans R₀.ordinary.closure_inside
  have hNew : ∀ U, PacketRequest.NewItemDomain K.core
      ((derivativeMonotoneSrc K ρ).raiseSideWeight (derivativeMonotoneRaise D K r'')) (derivativeMonotoneRaised D K r'') U →
      closure R'.ordinary.larger ⊆ U := by
    intro U hU
    have hR'' : PacketRequest.NewItemDomain K.core (R.withRoom R'.ordinary)
        (derivativeMonotoneRaised D K r'') U := by
      rw [hReq]
      exact hU
    exact hFitRaised.2.2 U hR''
  have hprep := K.prepare_room ((derivativeMonotoneSrc K ρ).raiseSideWeight (derivativeMonotoneRaise D K r''))
    (derivativeMonotoneRaised D K r'') hRhoQ R'.ordinary.larger R'.ordinary.smaller
    (hRoomSub.2.trans hV) (hRoomSub.1.trans hW)
    (subset_closure.trans R'.ordinary.closure_inside) hNew
  have hLarge : R₀.ordinary.larger ⊆
      (K.evaluationMap.prepare ((derivativeMonotoneSrc K ρ).raiseSideWeight (derivativeMonotoneRaise D K r''))).ordinary.larger := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p13
  have hSmall : R₀.ordinary.smaller ⊆
      (K.evaluationMap.prepare ((derivativeMonotoneSrc K ρ).raiseSideWeight (derivativeMonotoneRaise D K r''))).ordinary.smaller := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p12
  have hLarge2 : R'.ordinary.larger ⊆
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).ordinary.larger := fun x hx =>
    hprep.1 ⟨hLarge (hRoomSub.2 hx), hx⟩
  have hSmall2 : R'.ordinary.smaller ⊆
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).ordinary.smaller := fun x hx =>
    hprep.2 ⟨hSmall (hRoomSub.1 hx), hx⟩
  have hprRb : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).Refines Rb := by
    rw [derivativeMonotoneRaisedPrep_eq] at hLarge2 hSmall2 ⊢
    exact ⟨fun x hx => Finset.mem_union_right _ hx, fun x hx => hx, Finset.subset_union_right,
      fun u hu => List.mem_append_right _ hu, le_rfl, fun j => le_rfl,
      fun t ht => List.mem_append_right _ ht, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl,
      hSmall2, hLarge2, fun U hU => List.mem_append_right _ hU⟩
  have hGE : (K.evaluationMap.prepare (derivativeMonotoneSrc K r'')).GrowthExtension Rb := by
    rw [derivativeMonotoneRaisedPrep_eq] at hLarge2 hSmall2
    exact ⟨⟨fun x hx => Finset.mem_union_right _ hx, fun x hx => hx, Finset.subset_union_right,
      fun u hu => List.mem_append_right _ hu, le_max_left _ _, fun j => le_rfl,
      fun t ht => List.mem_append_right _ ht, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl,
      hSmall2, hLarge2, fun U hU => List.mem_append_right _ hU⟩,
      rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGEprep : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).GrowthExtension Rb := by
    have hprb := hprRb
    rw [derivativeMonotoneRaisedPrep_eq] at hprb ⊢
    exact growthExtension_raise_le hGE _ hprb.2.2.2.2.1
  have hValB : (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
        (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
      ∀ q sign (j : Fin m) z, z ∈ ((S₀.family.test q).geometry.room sign j).domain →
        (S₀.family.test q).ordinary.value z ∈ Rb.ordinary.larger := by
    intro hVal q sign j z hz
    have hbaseHist : (S.history q).baseHistory = S₀.history q := hImage.1 q
    have hRbase : (D.availability.state (S.history q).baseHistory).request = R₀ := by
      rw [hbaseHist]; exact S₀.request q
    have hTbase : HEq ((D.availability.state (S.history q).baseHistory).family.test ())
        (S₀.family.test q) := by rw [hbaseHist]; exact S₀.tests q
    have hcastBase := cast_family_test
      ((D.availability.state (S.history q).baseHistory).family) (S₀.family.test q) hRbase hTbase
    have hRS : ((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).request = R := S.request q
    have hTS : HEq (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family.test ())
        (S.family.test q) := S.tests q
    have hcastS := cast_family_test
      (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) (S.family.test q) hRS hTS
    have hzS : z ∈ ((S.family.test q).geometry.room sign j).domain := by
      rw [← hcastS, ← cast_test_room_domain _ hRS sign j,
        derivState_room_domain D K reads hcover (S.history q) sign j,
        cast_test_room_domain _ hRbase sign j, hcastBase]
      exact hz
    have hvalS : (S₀.family.test q).ordinary.value z =
        (S.family.test q).ordinary.value z := by
      rw [← hcastBase, ← cast_test_ordinary_value _ hRbase,
        ← derivState_ordinary_value D K reads hcover (S.history q),
        cast_test_ordinary_value _ hRS, hcastS]
    rw [hvalS]
    exact hVal q sign j z hzS
  exact ⟨hLaterB, hFitB, hGE, hGEprep, hValB⟩

/-- The later source request keeps the held demands of the source request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402. -/
theorem rebase_source_held (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {R R₀ R' : PacketRequest m n k b}
    (H : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover) rate R)
    (H₀ : SelectedHistoryFamily D.availability rate R₀)
    (hImage : H₀.ImageAlong DerivativeMonotoneHistory.baseHistory H)
    (hLater : LaterRequestExtension R R') (held : HeldDemandsKept R R') :
    HeldDemandsKept R₀ ((derivativeMonotoneNextRequest D K R₀
      { R' with ordinary := (H.history 0).request.ordinary }).withRoom R'.ordinary) := by
  obtain ⟨hReq, hpr0, _, _⟩ := rebase_frame D K reads hcover H H₀ hImage hLater
  let later : PacketRequest m n k b := { R' with ordinary := (H.history 0).request.ordinary }
  have kept : HeldDemandsKept ((derivativeMonotoneRaised D K (H.history 0).request).overlay R₀) later := by
    rw [← hReq]
    exact ⟨held.words, ⟨held.items.labels, held.items.uses, held.items.normalizations,
      held.items.transitions, held.items.earlierTransitions⟩, held.entries⟩
  have next := derivativeMonotoneNextRequest_held (D := D) reads hpr0 kept
  exact ⟨next.words, ⟨next.items.labels, next.items.uses, next.items.normalizations,
    next.items.transitions, next.items.earlierTransitions⟩, next.entries⟩

end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
