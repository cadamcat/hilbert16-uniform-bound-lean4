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
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayMemberData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedFamilyImage
import Hilbert16.FramePolynomial.SelectedFamilyProperties
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Aimed families of the selected polynomial availability

Source: 02-flags.tex:288–336,429–487; 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–790.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Aimed polynomial families at the actual planned request, obtained from
the source's aimed families at its prepared base. The source subsequence,
lead times, affine constraints and slow scalar profiles are retained on the
same paths; the polynomial states use one common evaluation and bound.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–790.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolySelectedAimed {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    let V := framePolySelectedAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule
    CertifiedAimedGrowthClause V D.uniform_forward_anchors.rateConstant g
      (D.uniform_forward_anchors.TransportCertificate (V' := V)
        (fun H : FramePolySelectedHistory D A p prepare Q g => H.source.context)
        D.uniform_forward_anchors.rateConstant g) := by
  intro V d M K T hM
  let R := (framePolyControlPlan A p D K).working
  let base := framePolyBase prepare (Q R) K
  let O := (D.plan base).working
  let Tctx := framePolyTargetsToContext A p R O T
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
    hconstraint, hcert, _, hprofile⟩ :=
    D.uniform_forward_anchors.forward_families.aimed d M base Tctx hM
  have hPO : (prepare (Q R)).Refines O :=
    (framePolyBase_refines prepare (Q R) K).trans (D.plan base).refines
  have hjoins : O.retainedJoins = K.retainedJoins :=
    (D.availability.initial_joins base).trans
      ((L.prepare_joinControls (Q R)).1.trans (hQjoin R).1)
  let I := framePolySelectedFamilyImage D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule K O S hPO hjoins
  have properties := framePolySelectedFamilyImage_properties D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule K O S hPO hjoins
  obtain ⟨hRO, hfamily⟩ := I.property.1
  have members := frameSelectedFrameOverlay_memberData hRO S I.val hfamily
    I.property.2.2.2.2.1
  have profile := (properties.2.2.2.2.2
    (fun q i => T.point (σ q) (Fin.castAdd k i))
    (fun q => (S.family.test q).workingAnchor + lead q)).2 hprofile
  have centers : (fun q => (S.family.test q).workingAnchor + lead q) =
      (fun q => (I.val.family.test q).workingAnchor + lead q) :=
    funext fun q => congrArg (fun a : ℝ => a + lead q) (members q).2.1.symm
  rw [centers] at profile
  refine ⟨σ, lead, I.val, hσ, hlead, hleadTendsto, ?_, ?_, ?_,
    properties.2.2.2.1 hslow, ?_, properties.1 hcert, properties.2.1, profile⟩
  · intro q
    rw [(members q).1, (members q).2.1]
    exact hanchor q
  · intro q
    exact (congrFun (members q).2.2.1 _).trans
      ((congrArg (fun a : ℝ => (S.family.test q).input ((a + lead q : ℝ) : ℂ))
        (members q).2.1).trans (hinput q))
  · intro q
    rw [(members q).2.2.2.2]
    exact hlift q
  · intro q z
    rw [(members q).2.2.2.1]
    exact hconstraint q z

end Hilbert16.FramePolynomial
