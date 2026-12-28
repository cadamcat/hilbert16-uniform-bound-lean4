import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.LocalElimination.TestLaws
/-! # Operand demands of a later formation request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v w s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

namespace ListRule

/-- Pull the later request through the formation rule at the fitted
ordinary room. Each operand retains its earlier items and receives the
demands of its selected readers. Source: `04-calculus.tex:34–77,223–241,291–313,409–429`. -/
def laterOperandRequest (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (selected : Set (Fin w)) (ask : ListRequest m n k w b)
    (room : OrdinaryRoom n b) : ListRequest m n k v b :=
  let demand (e : Fin w) := rule.need (rule.operand rule.top) (rule.next (ask.member e))
  let side := ∑ e, |(demand e).minimumSideWeight| + ∑ e, |rule.side (rule.next (ask.member e))|
  let cap (j : Fin m) : ℝ :=
    (insert (1 : ℝ) (Finset.univ.image fun e => rule.ceil (rule.next (ask.member e)) j)).min'
      (Finset.insert_nonempty _ _)
  have capPositive (j : Fin m) : 0 < cap j := by
    refine (Finset.lt_min'_iff _ _).mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact one_pos
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
      exact rule.ceil_positive _ _
  let controls := (capAnglesOff (raiseOrders ask.controls side (∑ e, (demand e).jetOrder)
    (∑ e, (demand e).taylorOrder) (∑ e, |(demand e).backstep|)) parent.controls.retainedJoins cap capPositive).withRoom room
  ⟨controls, fun x => gatherDemands (parent.items x) (fun e => rule.asked x (place e) (ask.member e))
    (rule.readersOf place selected x)⟩

/-- Authorization on the selected output members suffices at the
corresponding selected operand demands. The hypothesis is at this
parent, ask and fitted room. Source: `04-calculus.tex:34–77,223–241,409–429`. -/
def PreservesLaterAsk (rule : ListRule V Y G Z g)
    (LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (items : Fin w → PacketRequest m n k b) (selected : Set (Fin w))
    (ask : ListRequest m n k w b) (room : OrdinaryRoom n b) : Prop :=
  (∀ e ∈ selected, LaterAsk (parent.controls.withItems (items e)) (ask.member e)) →
    ∀ x ∈ rule.reads place selected,
      LaterAsk (parent.member x) ((rule.laterOperandRequest place parent selected ask room).member x)

/-- The fitted operand request leaves held angular ceilings at the
output ask's values. Source: `04-calculus.tex:34–77,417–429`. -/
theorem laterOperandRequest_held (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (selected : Set (Fin w)) (ask : ListRequest m n k w b)
    (room : OrdinaryRoom n b) {j : Fin m} (held : j ∈ parent.controls.retainedJoins) :
    (rule.laterOperandRequest place parent selected ask room).controls.maximumJoinEpsilon j =
      ask.controls.maximumJoinEpsilon j := by
  simp only [laterOperandRequest, PacketRequest.withRoom, capAnglesOff, if_pos held,
    raiseOrders, PacketRequest.raiseSideWeight]

end ListRule

section Append

variable (LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop)
  (parent : ListRequest m n k v b) (items : Fin (v + 1) → PacketRequest m n k b)
  (selected : Set (Fin (v + 1))) (ask : ListRequest m n k (v + 1) b) (room : OrdinaryRoom n b)

/-- The coordinate reads the scalar of the frame. Source: `04-calculus.tex:185–205,223–241,409–429`. -/
def coordinatePreservesLaterAsk (P : RealPacketField Tag F n b) {V : ServedChart P.core}
    {Y : Fin v → FrameAtom P.core} (x : Fin v) (own : (Y x).core = P.core) (j : Fin n)
    (G : Fin v → PacketRequest m n k b → ℝ) (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') : Prop :=
  let map : OperandMap (Y x) (coordinateAtom P j) := (atom_eq_context (Y x) own).symm ▸ coordinateOperandMap P j
  (map.rule (V := V) G shape).PreservesLaterAsk LaterAsk finSuccEquivLast parent items selected ask room

/-- Both kinds of independent derivative read the operand at the demand
of their retained tail. Source: `04-calculus.tex:191–205,291–313,409–429,504–534`. -/
def derivativePreservesLaterAsk (x : Fin v) (datum : Hilbert16.LocalElimination.ComplexDatumLaw (Y x).core)
    (slot : ComplexDerivativeSlot (n + k)) (leaves : DerivativeRule.Leaves (Y x) datum slot)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') : Prop :=
  ((DerivativeRule.operandMap leaves).rule (V := V) G shape).PreservesLaterAsk
    LaterAsk finSuccEquivLast parent items selected ask room

/-- The displayed monomial reads its operand at the prepared scale
demands. Source: `04-calculus.tex:191–196,291–313,409–429`. -/
def monomialPreservesLaterAsk (x : Fin v) (γ : Space m)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') : Prop :=
  ((monomialOperandMap (Y x) γ).rule (V := V) G shape).PreservesLaterAsk
    LaterAsk finSuccEquivLast parent items selected ask room

/-- The polynomial reads the frame and the selected operand occurrences
at their separate prepared demands. Source: `04-calculus.tex:191–196,280–313,409–429`. -/
def polynomialPreservesLaterAsk (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v)
    (own : (Y c₀).core = C) (input : Fin s → Fin v) (same : ∀ i, (Y (input i)).core = X.core i) : Prop :=
  (polynomialRule (V := V) X p c₀ own input same G).PreservesLaterAsk
    LaterAsk finSuccEquivLast parent items selected ask room

end Append

#print axioms ListRule.laterOperandRequest_held
#print axioms coordinatePreservesLaterAsk
#print axioms derivativePreservesLaterAsk
#print axioms monomialPreservesLaterAsk
#print axioms polynomialPreservesLaterAsk

end Hilbert16.CleanRoom.JointGrowth
