import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLabelGrowth
/-! # Old data retained by a scalar-profiled passive tail -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Unfold toState and the passive family lift. The old path and threshold
come from restriction.controlled.tests and .threshold. Use lift.value_eq
with the restriction's ordinary/input identity for the input projection,
restriction.agreement for lifts and lift_anchor for the working anchor.
The logarithm is T.logarithm; growth is restriction.growth followed by
passiveLiftLabelGrowth. No rational formula is used. -/
/-- An actual profile lift retains the old path, inputs, lateral lifts,
comparisons and every already obtained label-growth bound.
Source: 03-separation.tex:106–112; 04-calculus.tex:288–304,1089–1144. -/
theorem passiveProfileTailState_retained {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {q : ℕ} {r : Space q} {S : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (T : PassiveProfileTailState P q r S R target scalar) :
    (T.toState.family.test ()).path = (S.family.test ()).path ∧
    (∀ z, passiveInputProjection (𝕜 := ℂ) n q k
      ((T.toState.family.test ()).input z) = (S.family.test ()).input z) ∧
    (T.toState.evaluation ()).lift = (S.evaluation ()).lift ∧
    (T.toState.family.test ()).workingAnchor = T.anchor ∧
    T.toState.family.threshold = S.family.threshold ∧
    (∀ sign j l z,
      ((T.toState.family.test ()).geometry.determination sign j).logarithm l z =
        ((S.family.test ()).geometry.determination sign j).logarithm l z) ∧
    (∀ L K, PacketLabelGrowth S.family S.evaluation (passivePushRequest r L) K →
      PacketLabelGrowth T.toState.family T.toState.evaluation L K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (T.restriction.controlled.family.test ()).path = (S.family.test ()).path
    exact (T.restriction.controlled.tests ()).path
  · intro z
    change passiveInputProjection (𝕜 := ℂ) n q k
        ((passiveExtendTest (T.restriction.controlled.family.test ()) R
          (T.lift.lift ()).ordinary (T.lift.lift ()).anchor
          (T.lift.lift ()).anchor_eq (T.lift.lift ()).range
          (T.lift.lift ()).start_le).input z) =
      (S.family.test ()).input z
    exact (passiveExtendTest_input (T.restriction.controlled.family.test ()) R
      (T.lift.lift ()).ordinary (T.lift.lift ()).anchor
      (T.lift.lift ()).anchor_eq (T.lift.lift ()).range
      (T.lift.lift ()).start_le (T.lift.lift ()).value_eq z).trans
      (congrFun (T.restriction.controlled.tests ()).input z)
  · change ((T.lift.lift ()).evaluation (T.restriction.evaluation ())).lift =
      (S.evaluation ()).lift
    exact (T.restriction.agreement ()).lifts
  · change (T.lift.lift ()).anchor = T.anchor
    exact T.lift_anchor ()
  · change T.lift.family.threshold = S.family.threshold
    exact T.restriction.controlled.threshold
  · intro sign j l z
    change (((T.lift.lift ()).test).geometry.determination sign j).logarithm l z =
      ((S.family.test ()).geometry.determination sign j).logarithm l z
    exact T.logarithm sign j l z
  · intro Lr K h
    exact passiveLiftLabelGrowth T.lift T.restriction.evaluation Lr
      (T.restriction.growth (passivePushRequest r Lr) K h)

end Hilbert16.OrdinaryPacketPackages
