import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.HistoriesOnCommonFamily
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Pending.SeededCommonFamily
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Polynomial images of selected context families

Source: 03-separation.tex:78–112,1211–1287,1335–1354;
04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Build one common polynomial evaluation on a given selected context family,
then attach its exact members to those same actual histories. The context
family needs only its request, test and lift correspondence. The preparation
and retained joins are supplied at the actual context request.
Source: 03-separation.tex:78–112,1211–1287,1335–1354;
04-calculus.tex:34–77,95–127,245–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolySelectedFamilyImage {C : PacketCore Tag F n b} (D : PacketData C)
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
    (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines O)
    (hjoins : O.retainedJoins = K.retainedJoins) :
    let V := framePolySelectedAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule
    let R := (framePolyControlPlan A p D K).working.frameOverlay O
    {S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R //
      (∃ hRO : (framePolyControlPlan A p D K).working.Refines O,
        S'.family = S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) ∧
      S'.Exact ∧ S.ImageAlong
        (fun H : FramePolySelectedHistory D A p prepare Q g => H.source.context) S' ∧
      (∀ q, (S'.history q).source.input = K) ∧
      (∀ q, (S'.evaluation q).lift = (S.evaluation q).lift) ∧
      ∀ J : PacketRequest m n k b, J.Refines R →
        PacketLabelGrowth S'.family S'.evaluation J (g J) ∧
        ∀ q, PacketLabelGrowth (V.state (S'.history q)).family
          (V.state (S'.history q)).evaluation J (g J)} := by
  classical
  apply Classical.choice
  let R := (framePolyControlPlan A p D K).working
  obtain ⟨base, hbase⟩ := hstates (S.history 0)
  have hplanned : ∃ R₀ : PacketRequest m n k b, O = (D.plan R₀).working :=
    ⟨base, (S.request 0).symm.trans hbase⟩
  obtain ⟨hRO, E, hB, hlifts, hgrowth⟩ :=
    framePolySeededCommonFamily_exists D Src prepare refines W L
      A index hindex p Q g hQ hrule R O hPO hplanned ℕ
        S.family S.evaluation S.history S.request S.tests S.lifts
  let T := S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
  let B : DifferentiatedPacketBounds T E := Classical.choice hB
  obtain ⟨Hs, hHs⟩ := framePolyHistoriesOnCommonFamily_exists D hstates
    Src prepare refines W L A index hindex p Q g hQ hrule K O hRO hPO hjoins
      ℕ S.family S.evaluation S.history S.request S.tests S.lifts
  let selected := fun q => framePolySelectedHistoryOfFamily (Hs q) T E B q
    (hHs q).2.2.1 (hHs q).2.2.2.1
    ((hHs q).2.2.2.2.trans (funext fun sign => funext fun j => (hlifts q sign j).symm))
    (fun J hJ => framePolyLabelGrowth_reindex T E (fun _ : Unit => q) J (g J)
      (hgrowth J hJ))
  let S' : SelectedHistoryFamily
      (framePolySelectedAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule)
      D.uniform_forward_anchors.rateConstant (R.frameOverlay O) := {
    family := T
    evaluation := E
    bounds := B
    history := selected
    request := fun _ => rfl
    tests := fun _ => HEq.rfl
    lifts := fun _ => rfl
    forward := S.forward
    clock_split := S.clock_split
    controls := {
      start := S.controls.start
      start_bound := fun q => ((S.family.test q).weaken_commonStart_of_backstep
        (PacketRequest.frameOverlay_refines_right hRO) rfl).le.trans (S.controls.start_bound q)
      path_bound := S.controls.path_bound
      polylogPower := S.controls.polylogPower
      polylog_bound := S.controls.polylog_bound
      bufferPower := S.controls.bufferPower
      buffer_bound := S.controls.buffer_bound
      sideWeight := S.controls.sideWeight
      side_weight_bound := S.controls.side_weight_bound
      epsilon := S.controls.epsilon
      epsilon_positive := S.controls.epsilon_positive
      epsilon_fixed := S.controls.epsilon_fixed }
    anchors_far := S.anchors_far
    rate := fun q i u hu => S.rate q i u
      (((S.family.test q).commonStart_le_weakenCut (PacketRequest.frameOverlay_refines_right hRO)).trans_lt hu) }
  refine ⟨⟨S', ⟨hRO, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q
    exact ⟨B.reindex (fun _ : Unit => q), rfl⟩
  · exact ⟨fun q => (hHs q).2.1,
      (fun e he => ⟨e, he, rfl⟩), fun e he => ⟨e, he, rfl⟩⟩
  · exact fun q => (hHs q).1
  · exact fun q => funext fun sign => funext fun j => hlifts q sign j
  · intro J hJ
    exact ⟨hgrowth J hJ, fun q => (selected q).growth J hJ⟩

end Hilbert16.FramePolynomial
