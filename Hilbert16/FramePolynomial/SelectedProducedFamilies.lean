import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CommonSelectedHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Common polynomial anchor families with exact selected states

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Uniform polynomial anchor estimates with the corresponding states of the
selected polynomial availability. The one common evaluation and bound are
chosen before attaching the member histories, including in an ordinary
affine subspace through the germ.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolySelectedSubspaceProducedHistories_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let V := framePolySelectedAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule
    ∃ I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ J : PacketRequest m n k b, J.GrowthExtension K →
        PacketLabelGrowth I.family I.evaluation J (g J)) ∧
      ∃ B : DifferentiatedPacketBounds I.family I.evaluation,
      ∃ histories : ℕ → V.History, ∀ q,
        V.state (histories q) = {
          request := (framePolyPlan A p D prepare refines Q hQ K).working
          family := I.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => I.evaluation q
          bounds := B.reindex (fun _ : Unit => q) } ∧
        (V.state (histories q)).request = (framePolyPlan A p D prepare refines Q hQ K).working ∧
        HEq ((V.state (histories q)).family.test ()) (I.family.test q) ∧
        ((V.state (histories q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ J : PacketRequest m n k b, J.GrowthExtension K →
          PacketLabelGrowth (V.state (histories q)).family
            (V.state (histories q)).evaluation J (g J) := by
  let S := framePolyCommonSubspaceFamily D Src prepare refines W L
    A index hindex p Q g hQ hrule K T d M hconstraint
  let tests := framePolyCommonTests D A p prepare refines Q hQ K T g M S
  let Hs := framePolyCommonSelectedHistories D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hrule K T M S
  obtain ⟨hprofile, hspace, hbounds, hgeometry, hforward, hrate, hgrowth⟩ := tests.property
  refine ⟨tests.val, hprofile, hspace, hbounds, hgeometry, hforward, hrate, hgrowth,
    S.bounds, Hs.val, fun q => ?_⟩
  change (Hs.val q).state = _ ∧ (Hs.val q).state.request = _ ∧
    HEq ((Hs.val q).state.family.test ()) _ ∧ ((Hs.val q).state.evaluation ()).lift = _ ∧ _
  refine ⟨(Hs.property q).2.2, ?_, ?_, ?_, ?_⟩
  · rw [(Hs.property q).2.2]
  · rw [(Hs.property q).2.2]
    exact HEq.rfl
  · rw [(Hs.property q).2.2]
  · intro J hJ
    apply (Hs.val q).growth J
    rw [(Hs.property q).2.2]
    exact hJ.refines.trans (framePolyPlan A p D prepare refines Q hQ K).refines

end Hilbert16.FramePolynomial
