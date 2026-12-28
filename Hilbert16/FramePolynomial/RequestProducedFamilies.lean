import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.RequestHistoryOfSelected
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedProducedFamilies
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Initial anchor production on polynomial request histories

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The common polynomial subspace family is realized on the request
availability by retaining each selected member's whole state. Its single
family bound, geometry, profile and growth precede the member histories.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyRequestSubspaceProducedHistories_exists {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let V := framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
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
  intro V
  obtain ⟨I, hprofile, hspace, hbounds, hgeometry, hforward, hrate, hgrowth,
      B, selected, hselected⟩ :=
    framePolySelectedSubspaceProducedHistories_exists D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule K T d M hconstraint
  choose history hworking hcontext hstate using fun q =>
    framePolyRequestHistoryOfSelected_exists (selected q)
  refine ⟨I, hprofile, hspace, hbounds, hgeometry, hforward, hrate, hgrowth,
    B, history, fun q => ?_⟩
  change (history q).state = _ ∧ (history q).state.request = _ ∧
    HEq ((history q).state.family.test ()) _ ∧
    ((history q).state.evaluation ()).lift = _ ∧
    ∀ J : PacketRequest m n k b, J.GrowthExtension K →
      PacketLabelGrowth (history q).state.family (history q).state.evaluation J (g J)
  rw [hstate q]
  exact hselected q

/-- Initial uniform anchor production on the polynomial request availability.
The unconstrained family is the subspace construction with no equations;
its targets come from the original polynomial regime.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyRequestUniformAnchors {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    UniformAnchorProduction (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ)
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) := by
  refine {
    targets := fun R =>
      ({ polyOrdinaryRegime A p D with } : PacketRegimeWitness (framePolyCore A p)).targets_nonempty _
    produce := ?_ }
  intro K T
  let M : Fin 0 → Fin n → ℝ := fun e => Fin.elim0 e
  have hconstraint : ∀ q, OrdinaryConstraint b M
      (fun j => (T.point q (Fin.castAdd k j) : ℂ)) := by
    intro q e
    exact Fin.elim0 e
  obtain ⟨I, hprofile, hspace, hbounds, hgeometry, hforward, hrate, hgrowth,
      B, history, hhistory⟩ :=
    framePolyRequestSubspaceProducedHistories_exists D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule K T 0 M hconstraint
  exact ⟨I, hbounds, hgeometry, history, fun q =>
    ⟨(hhistory q).2.1, (hhistory q).2.2.1, (hhistory q).2.2.2.1⟩⟩

end Hilbert16.FramePolynomial
