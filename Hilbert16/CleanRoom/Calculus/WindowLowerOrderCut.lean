import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Reading a prepared trial at lower orders

The earlier trial can be sampled at the order needed for the real
sweeps. The older working request then reads its shorter cut at its
own jet and Taylor orders, on the same marked inputs.
Source: `02-flags.tex:288–322`; `04-calculus.tex:34–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ} {power : ℝ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials C near order A}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve}

/-- Read a higher-order serving at the same angles with a later cut
and the lower working orders. -/
def WindowFrameServing.atLowerOrderCut {Q : PacketRequest m n k b}
    (S : WindowFrameServing C mark power Q X)
    (fit : W.Refines Q) (angles : Q.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ Q.jetOrder)
    (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re) :
    WindowFrameServing C mark power W X := by
  let B := fullRoomWeakenFamily S.actual fit S.actual.commonBound le_rfl
  have earlier (i : ι) : (S.actual.test i).workingAnchor - Q.backstep ≤ (B.test i).workingAnchor - W.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((S.actual.test i).geometry.room sign j).domain :=
    fun _ h => (S.actual.test i).weaken_domain_subset fit h
  refine {
    actual := B
    free_log := S.free_log
    anchor := S.anchor
    marks := S.marks
    free_reference := S.free_reference
    joins := fun i => (S.joins i).trans angles
    side_power := S.side_power
    buffers := S.buffers
    ordinary := ?_
    started := fun i => (S.started i).trans ((S.actual.test i).commonStart_le_weakenCut fit)
    before := late
    references := fun i t past => S.references i t ((earlier i).trans_lt past)
    logarithm_eq := S.logarithm_eq
    rate_eq := S.rate_eq
    usable := fun i => ⟨(S.actual.test i).mem_weaken_domain fit (S.usable i).1 (late i), (S.usable i).2⟩
    clear := S.clear
    threshold_rateGap := S.threshold_rateGap
    ready := S.ready
    angular := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) S.angular
    taylor := ordinaryTaylorOnFittedCut S.actual fit paid
    seed := fun i => PacketFlagEvaluation.onRetainedSubrooms (S.seed i) rfl (sub i) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    lifts := S.lifts
    real_lift := fun i sign t past => S.real_lift i sign t ((earlier i).trans_lt past)
    growth := S.growth
    growth_pos := S.growth_pos
    grows := S.grows }
  · intro i
    change (S.actual.test i).ordinary.weaken fit.2.2.2.2.2.2.2.2.1 = X.tests.test W.jetOrder i
    rw [S.ordinary i]
    exact X.tests.test_weaken _ i

/-- Lowering the working orders leaves the original tunes, paths and every
marked point available for the reply. -/
theorem WindowFrameServing.atLowerOrderCut_test {Q : PacketRequest m n k b}
    (S : WindowFrameServing C mark power Q X)
    (fit : W.Refines Q) (angles : Q.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ Q.jetOrder)
    (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re) (i : ι) :
    ((S.atLowerOrderCut fit angles paid late).actual.test i) = (S.actual.test i).weaken fit := rfl

#print axioms WindowFrameServing.atLowerOrderCut
#print axioms WindowFrameServing.atLowerOrderCut_test

end Hilbert16.CleanRoom
