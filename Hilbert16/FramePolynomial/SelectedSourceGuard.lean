import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.RequestHistoryNext
/-! # Held source demands at the selected polynomial history

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313.
-/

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

theorem frameJointRequest_cutPlannedSourceGuard (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FramePlannedSourceGuard D A p prepare
      (fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)) g := by
  intro H R' _ kept
  exact frameJointRequest_cutHeldDemandsKept A p G G₀
    (framePolyControlPlan_listsFixedZeros A p D H.input) (framePolyHistory_plannedDemandsKept H R' kept)

end Hilbert16.FramePolynomial
