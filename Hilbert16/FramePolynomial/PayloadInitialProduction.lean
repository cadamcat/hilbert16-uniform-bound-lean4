import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.RequestProducedFamilies
import Hilbert16.FramePolynomial.PayloadRequestAvailability
/-! # Initial anchor production with retained polynomial payloads

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,288–313.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One original subspace family supplies the full payload bound, geometry,
profile and growth before its identical member histories are attached.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,288–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadRequestSubspaceProducedHistories_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)

    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyPayloadCore A p Z)
      (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let V := framePolyPayloadRequestAvailability D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    ∃ I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ J : PacketRequest m n k b, J.GrowthExtension K →
        PacketLabelGrowth I.family I.evaluation J (g J)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (framePolyPlan A p D prepare refines Q hQ K).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ J : PacketRequest m n k b, J.GrowthExtension K →
          PacketLabelGrowth (V.state (history q)).family
            (V.state (history q)).evaluation J (g J) := by
  intro V
  let T₀ := framePolyPayloadSourceTargets A p Z T
  have hconstraint₀ : ∀ q, OrdinaryConstraint b M (fun j => (T₀.point q (Fin.castAdd k j) : ℂ)) := by
    rw [show T₀.point = T.point from framePolyPayloadSourceTargets_point A p Z T]
    exact hconstraint
  obtain ⟨I₀, profile, subspace, bounds, geometry, forward, rate, growth,
      B, history, hhistory⟩ :=
    framePolyRequestSubspaceProducedHistories_exists D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule K T₀ d M hconstraint₀
  let I := framePolyPayloadAnchorCopy A p Z (T := T) I₀
  have family : I.family = I₀.family := framePolyPayloadAnchorCopy_family A p Z I₀
  refine ⟨I, framePolyPayloadAnchorCopy_profile A p Z I₀ (Classical.choice profile), ?_, ?_,
    ⟨framePolyPayloadAnchorCopy_geometry A p Z I₀ (Classical.choice geometry)⟩, ?_, ?_,
    fun J hJ => framePolyPayloadAnchorCopy_growth A p Z I₀ J (g J) (growth J hJ), history, fun q => ?_⟩
  · rw [family]
    exact subspace
  · exact ⟨framePolyPayloadAnchorCopy_bounds A p Z I₀ (Classical.choice bounds)⟩
  · rw [family]
    exact forward
  · rw [family]
    exact rate
  · obtain ⟨request, test, lift⟩ := framePolyPayloadRequestAvailability_member D hstates Src prepare
      refines W L A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
      (history q) (I₀.evaluation q) ⟨(hhistory q).2.1, (hhistory q).2.2.1, (hhistory q).2.2.2.1⟩
    refine ⟨request, ?_, ?_, fun J hJ => ?_⟩
    · rw [family]
      exact test
    · rw [show (I.evaluation q).lift = _ from framePolyPayloadAnchorCopy_lift A p Z I₀ q]
      exact lift
    · apply framePolyPayloadRequestAvailability_growth D hstates Src prepare refines W L
        A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule (history q) J
      exact request.symm ▸ (hJ.refines.trans (framePolyPlan A p D prepare refines Q hQ K).refines)

end Hilbert16.FramePolynomial
