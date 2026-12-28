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
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.LaterSourceRequest
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Held demands of the context request of a polynomial rebase

Source: 03-separation.tex:91–112,132–147,191–205; 04-calculus.tex:291–313.
-/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Transfer the held demands of the output rebase to the actual context
request, including the later library preparation. The working request of the
output lists the fixed zeros. -/
theorem framePolyCutRebase_held (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (p : PacketPolynomial s)
    (prepareWords : PreparationReadsWords prepare)
    (K O R' : PacketRequest m n k b) (hKO : K.Refines O)
    (zeros : ListsFixedZeros C K) (hjoins : O.retainedJoins = K.retainedJoins)
    (held : HeldDemandsKept (K.frameOverlay O) R') :
    let G := fun e => L.growthBound (index e)
    let G₀ := L.contextGrowthBound
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
    (prepare (Q K)).Refines O →
      HeldDemandsKept O (frameLaterSourceRequest O R' (framePolyBase prepare (Q R') R')) := by
  intro G G₀ Q prepared
  have canonical := framePolyCanonicalCutJoint A p G
    (fun e => L.growthBound_sameShape (index e)) G₀ L.contextGrowthBound_sameShape
  have priorJoins : O.retainedJoins = (prepare (Q K)).retainedJoins :=
    hjoins.trans ((L.prepare_joinControls (Q K)).1.trans (canonical.2.2.1 K).1).symm
  have source : HeldDemandsKept (Q K) (Q R') :=
    frameJointRequest_cutHeldDemandsKept A p G G₀ zeros
      (heldDemandsKept_frameOverlay_working hjoins held)
  have sourceZeros : ListsFixedZeros C (Q K) :=
    zeros.mono (((polyTransitionClosure_refines A p K).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p K))).trans (canonical.2.1 K))
  have words : WordsKept (prepare (Q K)) (prepare (Q R')) := by
    intro nonempty
    have oldJoins : (K.frameOverlay O).retainedJoins.Nonempty := priorJoins.symm ▸ nonempty
    exact framePolyCanonicalCut_readsWords A p G G₀ prepareWords (held.1 oldJoins)
  have paid : HeldPreparationItems (prepare (Q K)) (framePolyBase prepare (Q R') R') :=
    heldPreparationItems_congrLater (R := prepare (Q R')) rfl rfl rfl rfl
      (L.prepare_held sourceZeros source)
  have native : HeldDemandsKept O (framePolyBase prepare (Q R') R') :=
    frameLibraryPreparation_heldInContext prepared priorJoins
      ⟨words, paid.1, paid.2⟩
  have combined := heldDemandsKept_contextUnion hKO held native
  exact ⟨combined.words, ⟨combined.items.labels, combined.items.uses, combined.items.normalizations,
    combined.items.transitions, combined.items.earlierTransitions⟩, combined.entries⟩

#print axioms framePolyCutRebase_held

end Hilbert16.FramePolynomial
