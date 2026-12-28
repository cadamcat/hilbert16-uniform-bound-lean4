import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledChildIsolate
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindowBounds
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledFringePropagation
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The entire fringe of the chosen negative child

Use the same selected family for isolation and propagation.
The minimum old angle fixes the rate before the derivative
orders and the starting thresholds.
Source: `03-separation.tex:959–1115,1335–1374`, `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.ChildWindowBounds

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R Q : PacketRequest m n k b}
  {ι : Type} {P : PlannedPacketRequest C Q} {A : ControlledPacketTests F b P.working ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead price η ε : ℝ}

set_option maxHeartbeats 2400000 in
theorem fringe (h : ChildWindowBounds V d R P O rate lead price η ε)
    (label : (d.sign, PacketLabel.child d.band 0 d.exponent) ∈ P.working.labels)
    (w) (hw : w ∈ R.derivatives) :
    d.JetAt O w (η * collarFraction ε / 16) (lead + wedgeDelay m + 5) := by
  obtain ⟨B, G, b0, cg, collar⟩ := h.isolate w hw
  obtain ⟨regime⟩ := h.regime
  obtain ⟨_, within⟩ := h.within
  have explicit (i) : ExplicitRulesTo (O.family.test i).path
      ((O.family.test i).workingAnchor - P.working.backstep) := by
    rw [h.tests]
    exact within.explicit i
  have rates : CommonFar O.family O.family.threshold := by
    intro e he
    obtain ⟨x, hx, ex⟩ := O.family_threshold_expressions e he
    rw [ex]
    exact h.rates x hx
  have angles (j) : P.working.maximumJoinEpsilon j ≤ 1 :=
    (h.angles j).trans ((min_le_left _ _).trans (by norm_num))
  let q : Fin m := ⟨d.band.val + 1, d.next⟩
  have named : CommonFar O.family ⟨G.comparisons ++ A.threshold.comparisons⟩ := cg.append h.rates
  obtain ⟨H, ch, lift⟩ := fringePropagation O.bounds rates
    (LeftSlack.blockShape_of_saturated regime.flag_saturated) explicit (h.pay.2.2.1 h.empty)
    (j := d.band) (q := q) rfl angles (mul_pos h.distance.1 (collarFraction_pos h.low)) named
  refine ⟨B + 1 + 2, H, by positivity, ch, ?_⟩
  intro i z hit target late
  have after : (O.family.test i).geometry.commonStart + 4 < z.re := by
    rw [h.tests, PacketTest.geometry_backstep]
    unfold familyLead at late
    linarith [h.lead0, wedgeDelay_nonneg m]
  have pay := lift i d.sign z hit after ((O.ready_iff i _ _).mpr target.2.2)
    d.coefficients label w (h.pay.2.2.1 hw) (B + 1) (by linarith)
  have cost : (A.test i).path.joinCost d.band z.re = (O.family.test i).path.joinCost d.band z.re := by
    rw [h.tests]
  rw [cost]
  refine pay ?_
  intro v mem near ready
  obtain ⟨rg, ra⟩ := (RateThreshold.ready_append G A.threshold).mp ((O.ready_iff i _ _).mp ready)
  have later : lead + wedgeDelay m ≤ familyLead A i v := by
    unfold familyLead at *
    linarith
  exact (collar i v mem ⟨(A.test i).cut_le_re_of_mem_room (O.domain_subset i d.sign d.band mem.1),
    RateThreshold.Ready.rateReady ra, rg⟩ later).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

#print axioms fringe

end Hilbert16.CleanRoom.Route.ChildWindowBounds
