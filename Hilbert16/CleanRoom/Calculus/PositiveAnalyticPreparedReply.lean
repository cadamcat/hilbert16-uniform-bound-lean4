import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The prepared operand reads of an analytic reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- Read the analytic operands on the literal restriction of the
supplied longer family.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
def PreparedAnalyticOperandReads (H : RegularOperation A B) (V : ServedChart C)
    (O Q : PacketRequest m n k b) (U : Set (ComplexSpace n)) (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  ∀ {ι : Type} (fam : ControlledPacketTests F b O ι), O.ordinary.larger ⊆ U →
    fam.InAngularRooms → V.carrier.Carries fam →
    ∀ (P : PreparedBeforeData fam reserve reserve0)
      (weaken : O.Refines (O.withBackstep (O.backstep + reserve) (le_add_of_nonneg_right reserve0))),
      (∀ i, fam.test i = (P.reference.test i).weaken weaken) →
      AnalyticOperandReadsAt H fam Q

/-- A family supplied at the longer backstep gives the analytic operand
reads on its literal restriction to the reading cut.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem PreparedAnalyticOperandReads.onReference (H : RegularOperation A B) (V : ServedChart C)
    {O Q : PacketRequest m n k b} {U : Set (ComplexSpace n)} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (read : PreparedAnalyticOperandReads H V O Q U reserve reserve0)
    {ι : Type} (ref : ControlledPacketTests F b (O.withBackstep (O.backstep + reserve)
      (le_add_of_nonneg_right reserve0)) ι)
    (weaken : O.Refines (O.withBackstep (O.backstep + reserve) (le_add_of_nonneg_right reserve0)))
    (fit : O.ordinary.larger ⊆ U) (angular : ref.InAngularRooms) (carried : V.carrier.Carries ref)
    (floor : FloorAfterStarts ref) : AnalyticOperandReadsAt H (ref.weaken weaken rfl) Q := by
  let fam := ref.weaken weaken rfl
  have cutLe (i : ι) : (ref.test i).workingAnchor - (O.backstep + reserve) ≤
      (fam.test i).workingAnchor - O.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  have famAngular : fam.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines weaken (fun _ => rfl) angular
  have famCarried : V.carrier.Carries fam :=
    ⟨fun i => (carried.tuned i).mono (cutLe i), carried.side_power,
      fun i t ht => carried.references i t ((cutLe i).trans_lt ht),
      carried.taylor.map (weakenTaylor weaken rfl)⟩
  let prepared := PreparedBeforeData.ofRestriction reserve0 ref weaken rfl angular carried.tuned floor
  exact read fam fit famAngular famCarried prepared weaken (fun _ => rfl)

section Reply

variable {v : ℕ} {Y : Fin v → FrameAtom C} (V : ServedChart C) (c₀ : Fin v) (input : Fin s → Fin v)
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
  (H : RegularOperation A B) (rm : Room A H.domain) (free : rm.free = C.freeDomain)
  (G : Fin v → PacketRequest m n k b → ℝ) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
  (sideFloor : ℝ) (cap : TransitionRequest m → ℝ) (cap_positive : ∀ t, 0 < cap t)

local notation "operand" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "limits" => (analyticContourLimits H rm operand G cap shape sideFloor cap_positive)

include isContext isInput in
/-- At the selected list request, the literal restriction of the longer
family gives the analytic reply and its operand seeds.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem analyticReplyAt_of_preparedReference
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (S : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (read : PreparedAnalyticOperandReads H V W.controls S U reserve reserve0)
    (ref : ControlledPacketTests F b (W.controls.withBackstep (W.controls.backstep + reserve)
      (le_add_of_nonneg_right reserve0)) ι)
    (weaken : W.controls.Refines (W.controls.withBackstep (W.controls.backstep + reserve)
      (le_add_of_nonneg_right reserve0)))
    (fit : W.controls.ordinary.larger ⊆ U) (angular : ref.InAngularRooms) (carried : V.carrier.Carries ref)
    (floor : FloorAfterStarts ref) (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (E : ∀ i, PacketFlagEvaluation (core H rm) (((ref.weaken weaken rfl).withItems S).test i)) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core (((ref.weaken weaken rfl).withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
        AnalyticReplyAt c₀ input (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
          (analyticAtom H rm free) (analyticListGrowth H operand G) (W := W) (ref.weaken weaken rfl) S E src := by
  refine ⟨fun o i => operandSeed H rm c₀ input isContext isInput (E i) o,
    fun o i => operandSeed_lift H rm c₀ input isContext isInput (E i) o, ?_⟩
  exact analyticReplyAt_of_operandReads c₀ input isContext isInput H rm free G (W := W)
    (ref.weaken weaken rfl) S side marks backgrounds positive
    (PreparedAnalyticOperandReads.onReference H V read ref weaken fit angular carried floor) E

/-- Apply the prepared estimates on the actual working request of the
list reply. The earlier preparation restricts to the tests at that reply.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem analyticReplyAtOperandSeeds_of_preparedReads
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (schedule : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
      Af.InAngularRooms → V.carrier.Carries Af →
      ∀ S : PacketRequest m n k b, (limits).side S ≤ W.controls.minimumSideWeight →
        (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ (limits).ceil S t.band) →
        ∃ (U : Set (ComplexSpace n)) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
          W.controls.ordinary.larger ⊆ U ∧ PreparedAnalyticOperandReads H V W.controls S U reserve reserve0 ∧
          ∃ (P : PreparedBeforeData Af reserve reserve0)
            (weaken : W.controls.Refines (W.controls.withBackstep
              (W.controls.backstep + reserve) (le_add_of_nonneg_right reserve0))),
            ∀ i, Af.test i = (P.reference.test i).weaken weaken) :
    AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G (analyticListGrowth H operand G) := by
  refine analyticReplyAtOperandSeeds_of_windowAndDeletedCuts V c₀ input isContext isInput H rm free G shape
    sideFloor cap cap_positive marks backgrounds positive ?_
  intro u W ι Af angular carried S side ceiling E₀ Em bounds aligned canonical
  obtain ⟨U, reserve, reserve0, fit, read, P, weaken, literal⟩ := schedule Af angular carried S side ceiling
  exact read Af fit angular carried P weaken literal E₀ Em bounds aligned canonical

end Reply

#print axioms PreparedAnalyticOperandReads.onReference
#print axioms analyticReplyAt_of_preparedReference
#print axioms analyticReplyAtOperandSeeds_of_preparedReads

end Hilbert16.CleanRoom.PositiveAnalytic
