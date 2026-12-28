import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Continuable finite states on a selected path

A selected finite state is continued to a later request by a state on the
same path that refines the later request, extends the old request, keeps its
joins, lifts, join margins and good contours, and moves the working anchor to
the right. A class of states is closed when every member has such a
continuation inside the class for every later request. A state is
continuable when it lies in some closed class; the continuable states form
the largest closed class.

Source: `03-separation.tex:78–112,1211–1287`; `04-calculus.tex:34–42,67–77`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The state `s'` continues `s` to the later request `R'`: it refines `R'`,
extends the request of `s` and has the joins of `R'`, lies on the same path
with a working anchor further right, keeps the lifts, and keeps the join
margins and good contours of every retained join of `s` where both rooms
have started. Source: `03-separation.tex:106–109,1211–1287`;
`04-calculus.tex:34–42`. -/
def PathContinuationBase {C : PacketCore Tag F n b} (s : PacketPathState C)
    (R' : PacketRequest m n k b) (s' : PacketPathState C) : Prop :=
  R'.Refines s'.request ∧ LaterRequestExtension s.request s'.request ∧
    s'.request.retainedJoins = R'.retainedJoins ∧
    SamePacketPath (s.family.test ()) (s'.family.test ()) ∧
    (s.family.test ()).workingAnchor ≤ (s'.family.test ()).workingAnchor ∧
    (s'.evaluation ()).lift = (s.evaluation ()).lift ∧
    ∀ sign j, j ∈ s.request.retainedJoins →
      (s'.family.test ()).geometry.epsilon j = (s.family.test ()).geometry.epsilon j ∧
      ∀ u, ((s'.family.test ()).geometry.room sign j).start < u →
        ((s.family.test ()).geometry.room sign j).start < u →
        ((s'.family.test ()).geometry.room sign j).good u =
          ((s.family.test ()).geometry.room sign j).good u

/-- The full continuation: the base clauses, the retained collars beyond the old
start, and the requested entering-collar window.
Source: `03-separation.tex:106–112,147–148,159–172,203–204`; `04-calculus.tex:34–42`. -/
def PathContinuation {C : PacketCore Tag F n b} (s : PacketPathState C)
    (R' : PacketRequest m n k b) (s' : PacketPathState C) : Prop :=
  PathContinuationBase s R' s' ∧
    (∀ sign j, j ∈ s.request.retainedJoins →
      ∀ z ∈ ((s'.family.test ()).geometry.room sign j).collar,
        ((s.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
    R'.collarWindowConstant ≤ s'.request.collarWindowConstant

/-- A class of selected states in which every member is continued, inside
the class, to every later request. -/
def ContinuationClosed (C : PacketCore Tag F n b) (G : PacketPathState C → Prop) : Prop :=
  ∀ s, G s → ∀ (R' : PacketRequest m n k b), LaterRequestExtension s.request R' →
    ∃ s', G s' ∧ PathContinuation s R' s'

/-- A state lying in some class closed under continuation. -/
def Continuable (C : PacketCore Tag F n b) (s : PacketPathState C) : Prop :=
  ∃ G : PacketPathState C → Prop, ContinuationClosed C G ∧ G s

end Hilbert16.OneRateLayers.PathSupply
