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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.RequestHistoryOfSelected
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedAimedFamilies
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Certified aimed families on polynomial request histories

Source: 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–794.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Retain a whole selected family on the request-history carrier. Only its
history representation changes; its actual evaluations and common bound stay
on the same tests.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyRequestFamilyOfSelected {C : PacketCore Tag F n b} (D : PacketData C)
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
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolySelectedAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule) c R) :
    SelectedHistoryFamily
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R := by
  let history : ℕ → FramePolyRequestHistory D A p prepare Q g :=
    fun q => Classical.choose (framePolyRequestHistoryOfSelected_exists (S.history q))
  have hs := fun q => Classical.choose_spec (framePolyRequestHistoryOfSelected_exists (S.history q))
  refine {
    family := S.family
    evaluation := S.evaluation
    bounds := S.bounds
    history := history
    request := ?_
    tests := ?_
    lifts := ?_
    forward := S.forward
    clock_split := S.clock_split
    controls := S.controls
    anchors_far := S.anchors_far
    rate := S.rate }
  · intro q
    change (history q).state.request = R
    rw [(hs q).2.2]
    exact S.request q
  · intro q
    change HEq ((history q).state.family.test ()) (S.family.test q)
    rw [(hs q).2.2]
    exact S.tests q
  · intro q
    change ((history q).state.evaluation ()).lift = (S.evaluation q).lift
    rw [(hs q).2.2]
    exact S.lifts q

/-- The copied family retains its original context histories and whole
member states. The same original source certificate, comparisons and growth
therefore certify it on the request carrier.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127,288–304.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyRequestFamilyOfSelected_properties {C : PacketCore Tag F n b} (D : PacketData C)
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
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolySelectedAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule) c R) :
    let V := framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    let S' := framePolyRequestFamilyOfSelected D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
    (∀ q, (S'.history q).context = (S.history q).source.context) ∧
    (∀ q, V.state (S'.history q) =
      (framePolySelectedAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule).state (S.history q)) ∧
    (D.uniform_forward_anchors.TransportCertificate
      (fun H : FramePolySelectedHistory D A p prepare Q g => H.source.context) c g R S →
      D.uniform_forward_anchors.TransportCertificate
        (fun H : FramePolyRequestHistory D A p prepare Q g => H.context) c g R S') ∧
    ∀ K : PacketRequest m n k b, S.GrowthAt K g → S'.GrowthAt K g := by
  intro V S'
  have hctx : ∀ q, (S'.history q).context = (S.history q).source.context := fun q =>
    (Classical.choose_spec (framePolyRequestHistoryOfSelected_exists (S.history q))).2.1
  have hstate : ∀ q, V.state (S'.history q) =
      (framePolySelectedAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule).state (S.history q) := fun q =>
    (Classical.choose_spec (framePolyRequestHistoryOfSelected_exists (S.history q))).2.2
  refine ⟨hctx, hstate, ?_, ?_⟩
  · intro hcert
    obtain ⟨⟨O, S₀, himage, hcert₀⟩, hgrowth⟩ := hcert
    refine ⟨⟨O, S₀, ⟨fun q => (hctx q).trans (himage.1 q),
      himage.2.1, himage.2.2⟩, hcert₀⟩, hgrowth⟩
  · intro K hK J hJ
    obtain ⟨hfamily, hmembers⟩ := hK J hJ
    refine ⟨hfamily, fun q => ?_⟩
    exact (congrArg (fun st : PacketPathState (framePolyCore A p) =>
      PacketLabelGrowth st.family st.evaluation J (g J)) (hstate q)).mpr (hmembers q)

/-- The original selected aimed producer supplies aimed families on the
request availability, retaining its source certificate, exact targets,
scalar profile and request-level growth on the same family and states.
Source: 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–794.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyRequestAimed {C : PacketCore Tag F n b} (D : PacketData C)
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
    let V := framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    CertifiedAimedGrowthClause V D.uniform_forward_anchors.rateConstant g
      (D.uniform_forward_anchors.TransportCertificate (V' := V)
        (fun H : FramePolyRequestHistory D A p prepare Q g => H.context)
        D.uniform_forward_anchors.rateConstant g) := by
  intro V d M K T hM
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hconstraint, hcert, hgrowth, hprofile⟩ :=
    framePolySelectedAimed D hstates Src prepare refines W L A index hindex p
      Q g hQ hQjoin hQtransitions hWords hPlanned hrule d M K T hM
  let S' := framePolyRequestFamilyOfSelected D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
  have properties := framePolyRequestFamilyOfSelected_properties D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
  exact ⟨σ, lead, S', hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
    hconstraint, properties.2.2.1 hcert, properties.2.2.2 K hgrowth, hprofile⟩

end Hilbert16.FramePolynomial
