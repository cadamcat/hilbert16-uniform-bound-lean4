import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.RequestHistoryNext
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Held source demands at the selected polynomial history

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313.
-/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected source requests pass the held demands of the selected history on.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
def FrameSelectedSourceGuard (D : PacketData C) (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (H : FramePolyRequestHistory D A p prepare Q g) (R' : PacketRequest m n k b),
    LaterRequestExtension H.state.request R' → HeldDemandsKept H.state.request R' →
      HeldDemandsKept (Q H.working) (Q R')

/-- The fitted source requests pass the held demands of the planned history on.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
def FramePlannedSourceGuard (D : PacketData C) (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (H : FramePolyHistory D A p prepare Q g) (R' : PacketRequest m n k b),
    LaterRequestExtension H.state.request R' → HeldDemandsKept H.state.request R' →
      HeldDemandsKept (Q (framePolyControlPlan A p D H.input).working)
        (Q (framePolyControlPlan A p D R').working)

/-- For the actual joint polynomial source plan, the native held guard
provides the selected source demands before library preparation. -/
theorem frameJointRequest_selectedSourceGuard (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FrameSelectedSourceGuard D A p prepare (frameJointRequest A p G G₀) g := by
  intro H R' _ kept
  exact frameJointRequest_heldDemandsKept A p G G₀ H.zeros
    (heldDemandsKept_frameOverlay_working H.joins (H.request ▸ kept))

/-- The context-domain cut of the joint plan pays the same guard at
the two requests used to continue the selected payload history. -/
theorem frameJointRequest_cutSourceGuard (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FrameSelectedSourceGuard D A p prepare
      (fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)) g := by
  intro H R' _ kept
  exact frameJointRequest_cutHeldDemandsKept A p G G₀ H.zeros
    (heldDemandsKept_frameOverlay_working H.joins (H.request ▸ kept))

/-- The control plan of a later request keeps the held demands of the planned history. -/
theorem framePolyHistory_plannedDemandsKept {D : PacketData C} {A : PacketTuple C s}
    {p : PacketPolynomial s} {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ} (H : FramePolyHistory D A p prepare Q g)
    (R' : PacketRequest m n k b) (kept : HeldDemandsKept H.state.request R') :
    HeldDemandsKept (framePolyControlPlan A p D H.input).working
      (framePolyControlPlan A p D R').working := by
  have joins : (D.availability.state H.context).request.retainedJoins =
      (framePolyControlPlan A p D H.input).working.retainedJoins := H.joins
  have source := heldDemandsKept_frameOverlay_working joins kept
  have renewed := framePolyControlPlan_renewedHeld A p D ⟨source.items, source.entries⟩
  exact ⟨source.words, renewed.1, renewed.2⟩

theorem frameJointRequest_plannedSourceGuard (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FramePlannedSourceGuard D A p prepare (frameJointRequest A p G G₀) g := by
  intro H R' _ kept
  exact frameJointRequest_heldDemandsKept A p G G₀
    (framePolyControlPlan_listsFixedZeros A p D H.input) (framePolyHistory_plannedDemandsKept H R' kept)

theorem frameJointRequest_cutPlannedSourceGuard (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FramePlannedSourceGuard D A p prepare
      (fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)) g := by
  intro H R' _ kept
  exact frameJointRequest_cutHeldDemandsKept A p G G₀
    (framePolyControlPlan_listsFixedZeros A p D H.input) (framePolyHistory_plannedDemandsKept H R' kept)

/-- The selected payload source gives the complete successor receipt at the
literal later request. The old context is the one stored in the history. -/
theorem framePolyCanonicalCutRequestHistoryNext_exists (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (words : PreparationReadsWords prepare) :
    let G := fun e => L.growthBound (index e)
    let G₀ := L.contextGrowthBound
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
    let g := framePolyGrowthBound A p G G₀
    ∀ (H : FramePolyRequestHistory D A p prepare Q g) (R' : PacketRequest m n k b),
      LaterRequestExtension H.state.request R' → HeldDemandsKept H.state.request R' →
        Nonempty (FramePolyRequestHistoryStep H R') := by
  intro G G₀ Q g H R' later held
  have canonical := framePolyCanonicalCutJoint A p G
    (fun e => L.growthBound_sameShape (index e)) G₀ L.contextGrowthBound_sameShape
  exact framePolyRequestHistoryNext_exists D hstates Src prepare refines W L
    A index hindex p Q g canonical.2.1 canonical.2.2.1 (frameJointRequest_transitions A p G G₀)
    (framePolyCanonicalCut_readsWords A p G G₀ words) canonical.2.2.2 H R' later held
    ((frameJointRequest_cutSourceGuard D A p prepare g G G₀) H R' later held)

/-- The selected payload source also supplies the continuation through the
fitted control plans with the same stored context. -/
noncomputable def framePolyCanonicalCutPlannedHistoryNext (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (words : PreparationReadsWords prepare) :
    let G := fun e => L.growthBound (index e)
    let G₀ := L.contextGrowthBound
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
    let g := framePolyGrowthBound A p G G₀
    ∀ (H : FramePolyHistory D A p prepare Q g) (R' : PacketRequest m n k b),
      LaterRequestExtension H.state.request R' → HeldDemandsKept H.state.request R' →
        FramePolyHistoryStep H R' := by
  intro G G₀ Q g H R' later held
  have canonical := framePolyCanonicalCutJoint A p G
    (fun e => L.growthBound_sameShape (index e)) G₀ L.contextGrowthBound_sameShape
  exact framePolyHistoryNext D hstates Src prepare refines W L
    A index hindex p Q g canonical.2.1 canonical.2.2.1 (frameJointRequest_transitions A p G G₀)
    (framePolyCanonicalCut_readsWords A p G G₀ words) canonical.2.2.2 H R' later held
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g G G₀ H R' later held)

#print axioms frameJointRequest_plannedSourceGuard
#print axioms frameJointRequest_cutPlannedSourceGuard

end Hilbert16.FramePolynomial
