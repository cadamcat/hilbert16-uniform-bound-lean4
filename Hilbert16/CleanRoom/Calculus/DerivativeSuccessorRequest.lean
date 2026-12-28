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
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.Retest.FormalArray
/-! # The finite request of a derivative successor

Prepare the next derivative request on its base request before any
history is selected. Refined base answers then give the overlay request
and retain the fitted ordinary room.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:245–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

open private sourceClosed_local fits_of_new_subset refines_raise_copy from
  Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {symbols : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

set_option maxHeartbeats 4500000 in
/-- The derivative requests on the actual reached base answer depend
only on the two requests and the base answer's finite fit. -/
theorem derivative_successor_request (D : PacketData C) (K : DerivativeConstruction C symbols slot)
    {ρ R₀ R R' : PacketRequest m n k b} (hReq : R = (derivRaised D K ρ).overlay R₀)
    (hpr0 : (K.evaluationMap.prepare (derivRaised D K ρ)).Refines R₀)
    (hjoRho : R₀.retainedJoins = ρ.retainedJoins)
    (hLater : LaterRequestExtension R R') (hOrd : R'.ordinary = R.ordinary) (hFit : OrdinaryRoomFits K.core R R') :
    let rNext := R'.withRoom ρ.ordinary
    let Rb := (derivNextRequest D K R₀ rNext).withRoom R₀.ordinary
    LaterRequestExtension R₀ Rb ∧ OrdinaryRoomFits C R₀ Rb ∧
    (K.evaluationMap.prepare (derivRaised D K rNext)).Refines Rb ∧
    Rb.retainedJoins = R'.retainedJoins ∧
    ∀ R₂, Rb.Refines R₂ → LaterRequestExtension R₀ R₂ → OrdinaryRoomFits C R₀ R₂ →
      R₂.retainedJoins = Rb.retainedJoins → Rb.collarWindowConstant ≤ R₂.collarWindowConstant →
      let W := (derivRaised D K rNext).overlay R₂
      R'.Refines W ∧ LaterRequestExtension R W ∧ OrdinaryRoomFits K.core R W ∧
      W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant := by
  dsimp only
  let rNext : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
  -- the base later request: the join of the base request with the prepared raised `rNext`,
  -- on the base room
  let Rb : PacketRequest m n k b := (derivNextRequest D K R₀ rNext).withRoom R₀.ordinary
  have hLaterB : LaterRequestExtension R₀ Rb := by
    have hL := hLater
    rw [hReq] at hL
    obtain ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩, hEps, hAng, hSafe,
      hCollar, hNorm, old⟩ := hL
    have hP := derivPrepared_controlsLoose K rNext
    refine ⟨⟨Finset.subset_union_left, ?_, Finset.subset_union_left,
      fun u hu' => List.mem_append_left _ hu', ?_, ?_,
      fun t ht' => List.mem_append_left _ ht', ?_, ?_, ?_, ?_, Subset.rfl, Subset.rfl,
      fun U hU => List.mem_append_left _ hU⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ (K.evaluationMap.prepare (derivControlPlan K rNext).working).retainedJoins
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
      change p ∈ (K.evaluationMap.prepare (derivControlPlan K rNext).working).angularBufferPowers
      rw [hP.angularBufferPowers]
      exact hAng p hp
    · exact (le_of_eq hP.safeIntervalLength).trans hSafe
    · exact hCollar.trans (le_of_eq hP.collarWindowConstant.symm)
    · intro r hr hnot j hj' l hlj
      change r ∈ (K.evaluationMap.prepare (derivControlPlan K rNext).working).normalizations at hr
      rw [hP.normalizations] at hr
      exact hNorm r hr hnot j hj' l hlj
    · intro t ht hj
      rcases List.mem_append.mp ht with kept | fresh
      · exact kept
      obtain ⟨u, hu, eq, use⟩ := K.evaluationMap.prepare_transitions
        (derivSrc K rNext) (derivRaised D K ρ) t fresh
      exact hpr0.2.2.2.2.2.2.1 t (use (old u hu (eq.symm ▸ hj)))
  have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
  have hpr0b : (derivBaseRequest D K ρ).Refines R₀ := by
    rw [← derivRaisedPrep_eq]
    exact hpr0
  -- the source plan of `ρ` refines that of `rNext`, and the derivative request `ρ` refines `rNext`
  -- the source plan of `ρ` refines the source plan of `rNext`
  have hSrcRef : (derivSrc K ρ).Refines (derivSrc K rNext) := by
    have hLR := hLater
    rw [hReq] at hLR
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := hLR.1
    have hPρ := derivPrepared_controlsLoose K ρ
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ :=
      K.evaluationMap.refines (derivControlPlan K ρ).working
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K rNext).refines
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
      have hx1 : x ∈ (K.evaluationMap.prepare (derivControlPlan K ρ).working).normalizations := by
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
  have hR0R' : R₀.minimumSideWeight ≤ R'.minimumSideWeight := by
    have hL := hLater
    rw [hReq] at hL
    exact hL.1.2.2.2.2.1
  have hsrMsw : R₀.minimumSideWeight ≤ (derivSrc K rNext).minimumSideWeight :=
    hR0R'.trans (derivControlPlan K rNext).refines.2.2.2.2.1
  have hdρ : derivRaise D K ρ ≤ R₀.minimumSideWeight := by
    have h := (K.evaluationMap.refines (derivRaised D K ρ)).2.2.2.2.1.trans hpr0.2.2.2.2.1
    exact (le_max_right _ _).trans h
  have hRhoRho : (derivRaised D K ρ).Refines (derivRaised D K rNext) := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hSrcRef
    refine ⟨s1, s2, s3, s4, ?_, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩
    exact max_le (s5.trans (le_max_left _ _)) (hdρ.trans (hsrMsw.trans (le_max_left _ _)))
  have hFitR : OrdinaryRoomFits K.core R (derivRaised D K rNext) := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ R (by rw [hReq]; rfl) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl)
    exact sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu R R'
      (derivRaised D K rNext) hcl.1 hcl.2 hFit rfl rfl rfl (fun U hU hnot => hFit.2.1 U hU hnot)
  have hFitBout : OrdinaryRoomFits C R₀ (K.evaluationMap.prepare (derivRaised D K rNext)) :=
    K.roomFit.prepare_roomFits (derivRaised D K ρ) (derivRaised D K rNext) R₀ hRhoRho
      (by rw [← hReq]; exact hFitR) hpr0
  have hFitB : OrdinaryRoomFits C R₀ Rb := by
    rw [derivRaisedPrep_eq] at hFitBout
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
  have hRhoQ : ((derivSrc K ρ).raiseSideWeight (derivRaise D K rNext)).Refines
      (derivRaised D K rNext) :=
    refines_raise_copy hSrcRef (derivRaise D K rNext)
  -- the room of `rNext` contains the base room of `R₀`, through the preparation of `ρ`
  have hV : R₀.ordinary.larger ⊆ (derivRaised D K rNext).ordinary.larger := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivRaised D K ρ)
    exact e13.trans g13
  have hW : R₀.ordinary.smaller ⊆ (derivRaised D K rNext).ordinary.smaller := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivRaised D K ρ)
    exact e12.trans g12
  have hWV : R₀.ordinary.smaller ⊆ R₀.ordinary.larger :=
    subset_closure.trans R₀.ordinary.closure_inside
  have hNew : ∀ U, PacketRequest.NewItemDomain K.core
      ((derivSrc K ρ).raiseSideWeight (derivRaise D K rNext)) (derivRaised D K rNext) U →
      closure R₀.ordinary.larger ⊆ U := by
    intro U hU
    have needed : PacketRequest.NewItemDomain K.core R (derivRaised D K rNext) U := by
      rw [hReq]
      exact hU
    rw [← hRoom]
    exact hFitR.2.2 U needed
  have hprep := K.prepare_room ((derivSrc K ρ).raiseSideWeight (derivRaise D K rNext))
    (derivRaised D K rNext) hRhoQ R₀.ordinary.larger R₀.ordinary.smaller hV hW hWV hNew
  have hLarge : R₀.ordinary.larger ⊆
      (K.evaluationMap.prepare ((derivSrc K ρ).raiseSideWeight (derivRaise D K rNext))).ordinary.larger := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p13
  have hSmall : R₀.ordinary.smaller ⊆
      (K.evaluationMap.prepare ((derivSrc K ρ).raiseSideWeight (derivRaise D K rNext))).ordinary.smaller := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p12
  have hLarge2 : R₀.ordinary.larger ⊆
      (K.evaluationMap.prepare (derivRaised D K rNext)).ordinary.larger := fun x hx =>
    hprep.1 ⟨hLarge hx, hx⟩
  have hSmall2 : R₀.ordinary.smaller ⊆
      (K.evaluationMap.prepare (derivRaised D K rNext)).ordinary.smaller := fun x hx =>
    hprep.2 ⟨hSmall hx, hx⟩
  have hprRb : (K.evaluationMap.prepare (derivRaised D K rNext)).Refines Rb := by
    rw [derivRaisedPrep_eq] at hLarge2 hSmall2 ⊢
    exact ⟨fun x hx => Finset.mem_union_right _ hx, fun x hx => hx, Finset.subset_union_right,
      fun u hu => List.mem_append_right _ hu, le_rfl, fun j => le_rfl,
      fun t ht => List.mem_append_right _ ht, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl,
      hSmall2, hLarge2, fun U hU => List.mem_append_right _ hU⟩
  have hRbJoins : Rb.retainedJoins = R'.retainedJoins :=
    (derivPrepared_controlsLoose K rNext).retainedJoins
  refine ⟨hLaterB, hFitB, hprRb, hRbJoins, ?_⟩
  intro R₂ hRef₂ hLater₂ hFit₂ hJoins₂ hCollar₂
  have hRefOut : R'.Refines ((derivRaised D K rNext).overlay R₂) := by
    have hP := derivPrepared_controlsLoose K rNext
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hRef₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K rNext).refines
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivControlPlan K rNext).working
    have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
    refine ⟨h1, ?_, h3, h4, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show R'.retainedJoins ⊆ R₂.retainedJoins
      exact (hJoins₂.trans hRbJoins).ge
    · exact ((h5.trans g5).trans (le_max_left _ _)).trans a5
    · intro j
      exact (a6 j).trans (congrFun hP.maximumJoinEpsilon j).le
    · intro x hx
      exact a8 (by
        show x ∈ (K.evaluationMap.prepare (derivControlPlan K rNext).working).normalizations
        rw [hP.normalizations]
        exact hx)
    · exact hP.jetOrder.trans a9
    · exact hP.taylorOrder.trans a10
    · exact (le_of_eq hP.backstep.symm).trans a11
    · show R₂.ordinary.smaller ⊆ R'.ordinary.smaller
      rw [hOrd, hRoom]
      exact a12
    · show R₂.ordinary.larger ⊆ R'.ordinary.larger
      rw [hOrd, hRoom]
      exact a13
    · intro U hU
      exact a14 U (List.mem_append_right _ (g14 U (h14 U hU)))
  have hLaterOut : LaterRequestExtension R ((derivRaised D K rNext).overlay R₂) := by
    have hLR := hLater
    rw [hReq] at hLR ⊢
    obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, le2, le3, le4, le5,
      le6, old⟩ := hLR
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5,
      oe6, _⟩ := hLater₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K rNext).refines
    exact ⟨⟨fun x hx => h1 (l1 hx), o2, fun x hx => h3 (l3 hx), fun u hu => h4 u (l4 u hu), o5, o6,
      fun t ht => h7 t (l7 t ht), o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5, oe6, old⟩
  have hFitOut : OrdinaryRoomFits K.core R ((derivRaised D K rNext).overlay R₂) := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ R (by rw [hReq]; rfl) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl)
    refine sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu R R'
      ((derivRaised D K rNext).overlay R₂) hcl.1 hcl.2 hFit rfl rfl rfl ?_
    intro U hU hnot
    rw [hReq] at hnot ⊢
    exact hFit₂.2.1 U hU hnot
  exact ⟨hRefOut, hLaterOut, hFitOut, hJoins₂.trans hRbJoins,
    ((derivPrepared_controlsLoose K rNext).collarWindowConstant).symm.le.trans hCollar₂⟩

#print axioms derivative_successor_request

end Hilbert16.CleanRoom.JointGrowth
