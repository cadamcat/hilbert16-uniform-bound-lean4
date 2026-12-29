import Hilbert16.Blueprint.PacketData
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
/-! # Capped later answers with paid derivative words -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select a later answer at the same finite class, carrying a receipt
on that actual answer. -/
def PreparedListAnswerData.SelectsLaterWithReceipt
    (A : PreparedListAnswerData V L G) (a : A.Answer) (part : Set (Fin v))
    (R : ListRequest m n k v b) (cap : Fin m → ℝ) (receipt : A.Answer → Prop) : Prop :=
  ∀ Q : ListRequest m n k v b, Q.items = R.items → R.controls.SameExceptAngles Q.controls →
    (∀ j, Q.controls.maximumJoinEpsilon j ≤ cap j) →
    (∀ e ∈ part, LaterRequestExtension ((A.working a).member e) (Q.member e)) →
    (∀ e ∈ part, HeldDemandsKept ((A.working a).member e) (Q.member e)) →
    ∃ next, LaterAnswerSelected A a part Q next ∧ receipt next

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
