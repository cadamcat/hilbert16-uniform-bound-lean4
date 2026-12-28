import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The analytic reply on the literal restriction of an earlier family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} (V : ServedChart C) (c₀ : Fin v) (input : Fin s → Fin v)
  (H : RegularOperation T coeff) (rm : Room T H.domain) (free : rm.free = C.freeDomain)
  (G : Fin v → PacketRequest m n k b → ℝ)

local notation "operand" => (fun o : Option (Fin s) => Option.elim o c₀ input)

/-- At the scheduled controls, the earlier literal reference supplies the
window and the cleaned transitions of the operands.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
def AnalyticOperandReadsOnReference (O Q : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  ∀ {ι : Type} (A : ControlledPacketTests F b O ι), O.ordinary.larger ⊆ U →
    A.InAngularRooms → V.carrier.Carries A → AnalyticLiteralReference A reserve reserve0 →
    AnalyticOperandReadsAt H A Q

/-- At the actual reading tests, the operand reply uses the literal
preparation of those tests. Its threshold is on the reading family.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem analyticReplyAt_of_literalReference (isContext : (Y c₀).core = C)
    (isInput : ∀ e, (Y (input e)).core = T.core e)
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
    (A : ControlledPacketTests F b W.controls ι) (S : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (read : AnalyticOperandReadsOnReference V H W.controls S U reserve reserve0)
    (room : W.controls.ordinary.larger ⊆ U) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (prepared : AnalyticLiteralReference A reserve reserve0)
    (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    (E : ∀ i, PacketFlagEvaluation (core H rm) ((A.withItems S).test i)) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core ((A.withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
        AnalyticReplyAt c₀ input (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
          (analyticAtom H rm free) (analyticListGrowth H operand G) A S E src := by
  refine ⟨fun o i => operandSeed H rm c₀ input isContext isInput (E i) o,
    fun o i => operandSeed_lift H rm c₀ input isContext isInput (E i) o, ?_⟩
  exact analyticReplyAt_of_operandReads c₀ input isContext isInput H rm free G A S side
    marks backgrounds positive (read A room angular carried prepared) E

/-- The selected analytic operation replies on the restriction of any
angular family carried at the longer request.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem analyticReplyAt_of_longerFamily (isContext : (Y c₀).core = C)
    (isInput : ∀ e, (Y (input e)).core = T.core e)
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
    (S : PacketRequest m n k b) {U : Set (ComplexSpace n)} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (read : AnalyticOperandReadsOnReference V H W.controls S U reserve reserve0)
    (reference : ControlledPacketTests F b (W.controls.withBackstep (W.controls.backstep + reserve)
      (le_add_of_nonneg_right reserve0)) ι)
    (fit : W.controls.Refines (W.controls.withBackstep (W.controls.backstep + reserve)
      (le_add_of_nonneg_right reserve0)))
    (room : W.controls.ordinary.larger ⊆ U) (angular : reference.InAngularRooms)
    (carried : V.carrier.Carries reference)
    (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    (E : ∀ i, PacketFlagEvaluation (core H rm) (((reference.weaken fit rfl).withItems S).test i)) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core (((reference.weaken fit rfl).withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
        AnalyticReplyAt c₀ input (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
          (analyticAtom H rm free) (analyticListGrowth H operand G) (W := W) (reference.weaken fit rfl) S E src := by
  let A := reference.weaken fit rfl
  have before (i : ι) : (reference.test i).workingAnchor - (W.controls.backstep + reserve) ≤
      (A.test i).workingAnchor - W.controls.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  exact analyticReplyAt_of_literalReference V c₀ input H rm free G isContext isInput A S read room
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    ⟨fun i => (carried.tuned i).mono (before i), carried.side_power,
      fun i t ht => carried.references i t ((before i).trans_lt ht),
      carried.taylor.map (weakenTaylor fit rfl)⟩
    (AnalyticLiteralReference.ofRestriction reference fit angular carried.tuned) side marks backgrounds positive E

#print axioms analyticReplyAt_of_literalReference
#print axioms analyticReplyAt_of_longerFamily

end Hilbert16.CleanRoom.PositiveAnalytic
