import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UnionLiftedEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # Native evaluations for raw coherence on a retained inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Enlarge the open main raw domains of a native evaluation using
additional evaluations on the same input and at the same marks.
Source: 04-calculus.tex:90–109,141–158,223–241. -/
def evaluationWithExtendedRawDomains {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (U : PacketEvaluation C T)
    (extra : Bool → PacketLabel m → Set ℂ) (opened : ∀ sign label, IsOpen (extra sign label))
    (eval : ∀ sign label, LiftedEvaluation (C.raw sign label) (extra sign label) T.input)
    (marks : ∀ sign label, (U.raw sign label).lift = (eval sign label).lift) : PacketEvaluation C T :=
  { U with
    domain := fun sign label => U.domain sign label ∪ extra sign label
    domain_open := fun sign label => (U.domain_open sign label).union (opened sign label)
    raw := fun sign label => (U.raw sign label).unionAtSameLift (eval sign label)
      (U.domain_open sign label) (opened sign label) (marks sign label)
    requested_band := fun sign j α present _ h => Or.inl (U.requested_band sign j α present h)
    raw_lift := U.raw_lift
    raw_terminal_lift := U.raw_terminal_lift
    requested_domains := by
      intro u present owned
      have covered := U.requested_domains u present owned
      cases h : u.backgroundNode with
      | none =>
          rw [h] at covered
          exact fun _ hz => Or.inl (covered hz)
      | some l =>
          rw [h] at covered
          exact covered }

#print axioms evaluationWithExtendedRawDomains
end Hilbert16.CleanRoom.JointGrowth
