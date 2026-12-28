import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.SelectedHistory
/-!
# Polynomial states over arbitrary finite requests

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A polynomial state on the actual source history at a finite request.
The controlled state retains that source's test and lifts, while its common
threshold and bounds can have been chosen with other members of a family.
The finite request lists the fixed zeros, as the first source plan does.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158. -/
structure FramePolyRequestHistory {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare Q : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) where
  working : PacketRequest m n k b
  zeros : ListsFixedZeros C working
  context : D.availability.History
  prepared : (prepare (Q working)).Refines (D.availability.state context).request
  refines : working.Refines (D.availability.state context).request
  joins : (D.availability.state context).request.retainedJoins = working.retainedJoins
  state : PacketPathState (framePolyCore A p)
  request : state.request = working.frameOverlay (D.availability.state context).request
  tests : HEq (state.family.test ())
    (((D.availability.state context).family.weaken
      (PacketRequest.frameOverlay_refines_right refines) rfl).test ())
  lifts : (state.evaluation ()).lift = ((D.availability.state context).evaluation ()).lift
  growth : ∀ J : PacketRequest m n k b, J.Refines state.request →
    PacketLabelGrowth state.family state.evaluation J (g J)

/-- An actual context successor and its polynomial state at the requested
finite endpoint, retaining paths, lifts, joins and collars.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158. -/
structure FramePolyRequestHistoryStep {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ}
    (H : FramePolyRequestHistory D A p prepare Q g) (R' : PacketRequest m n k b) where
  contextRequest : PacketRequest m n k b
  contextExtension : LaterRequestExtension (D.availability.state H.context).request contextRequest
  contextWords : HeldDemandsKept (D.availability.state H.context).request contextRequest
  history : FramePolyRequestHistory D A p prepare Q g
  working : history.working = R'
  context : history.context = D.availability.next H.context contextRequest contextExtension contextWords
  requested : R'.Refines history.state.request
  compatible : LaterRequestExtension H.state.request history.state.request
  retained : history.state.request.retainedJoins = R'.retainedJoins
  same_path : SamePacketPath (H.state.family.test ()) (history.state.family.test ())
  anchor : (H.state.family.test ()).workingAnchor ≤ (history.state.family.test ()).workingAnchor
  lifts : (history.state.evaluation ()).lift = (H.state.evaluation ()).lift
  joins : ∀ sign (j : Fin m), j ∈ H.state.request.retainedJoins →
    (history.state.family.test ()).geometry.epsilon j =
      (H.state.family.test ()).geometry.epsilon j ∧
    ∀ u, ((history.state.family.test ()).geometry.room sign j).start < u →
      ((H.state.family.test ()).geometry.room sign j).start < u →
      ((history.state.family.test ()).geometry.room sign j).good u =
        ((H.state.family.test ()).geometry.room sign j).good u
  join_collars : ∀ sign (j : Fin m), j ∈ H.state.request.retainedJoins → j.val + 1 < m →
    ∀ z ∈ ((history.state.family.test ()).geometry.room sign j).collar,
      ((H.state.family.test ()).geometry.room sign j).start < z.re →
      z ∈ ((H.state.family.test ()).geometry.room sign j).collar
  collarWindow : R'.collarWindowConstant ≤ history.state.request.collarWindowConstant

end Hilbert16.FramePolynomial
