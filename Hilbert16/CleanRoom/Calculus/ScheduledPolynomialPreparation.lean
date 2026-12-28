import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
/-! # The polynomial demand on a selected list

The context and each operand use the same closed output request.
An occurrence selected also as the context reads the joint request,
which includes the background terms. Every other occurrence needs
only the input source request.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:141–158,245–313,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open PositiveAnalytic

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}

set_option maxHeartbeats 2600000 in
theorem polynomialKeepsHeld (X : PacketTuple C s) (p : PacketPolynomial s) (c : Fin v)
    (context : (Y c).core = C) (pick : Fin s → Fin v) (selected : ∀ i, (Y (pick i)).core = X.core i)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (preserves : SourcePlanPreserves (framePolyCore X p))
    (input : ∀ {R Q}, ListsFixedZeros (framePolyCore X p) R → HeldDemandsKept R Q →
      HeldDemandsKept (inputSource X p R) (inputSource X p Q))
    (joint : ∀ {R Q}, ListsFixedZeros (framePolyCore X p) R → HeldDemandsKept R Q →
      HeldDemandsKept (frameJointRequest X p (G ∘ pick) (G c) R)
        (frameJointRequest X p (G ∘ pick) (G c) Q)) :
    (polynomialRule (V := V) X p c context pick selected G).KeepsHeld := by
  intro o O R Q closed _ held
  let rule := polynomialRule (V := V) X p c context pick selected G
  let x := rule.operand o
  have next : HeldDemandsKept R (polynomialNext X p Q) :=
    sourceNext_held preserves closed.1 (held_at_items closed.2.1 held)
  apply held_with_items ((rule.need_joins x R).trans closed.2.1)
  change HeldDemandsKept (polynomialNeed X p G c pick x R)
    (polynomialNeed X p G c pick x (polynomialNext X p Q))
  unfold polynomialNeed
  split_ifs
  · exact joint closed.2.2 next
  · exact input closed.2.2 next

#print axioms polynomialKeepsHeld

end Hilbert16.CleanRoom.JointGrowth
