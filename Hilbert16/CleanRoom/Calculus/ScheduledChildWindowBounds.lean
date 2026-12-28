import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledPriorCollar
import Hilbert16.CleanRoom.Calculus.ScheduledPriorSibling
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.Arithmetic
/-! # The estimates used at the selected negative child

The transition terms, their next-band growth and the earlier
fringes all come from the same planned response. The margin of
the original child is independent of the requested derivatives.
Source: `03-separation.tex:91–172,1053–1115`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R Q : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {ι : Type} {P : PlannedPacketRequest C Q} {A : ControlledPacketTests F b P.working ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead price η ε : ℝ}

theorem DeletedChild.asked (d : DeletedChild C) (budget : ∀ t ∈ R.transitions, t.budget = 1)
    (gaps : GapTransitionsAtBands R) : d.transition ∈ R.transitions := by
  obtain ⟨⟨s, j, π, t⟩, h, hs, hj, zero, _⟩ := gaps d.sign d.band
  have one := budget _ h
  dsimp only at hs hj zero one
  subst s j
  rw [zero, one] at h
  exact h

structure ChildWindowBounds (V : ServedChart K) (d : DeletedChild C)
    (R : PacketRequest m n k b) (P : PlannedPacketRequest C Q)
    {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (rate lead price η ε : ℝ) : Prop where
  regime : Nonempty (PacketRegimeWitness C)
  read : AtlasFarReads V.chart C.toPacketAtlas
  positive : C.tree.array.IsPositive
  domains : GapDomains C (closure P.working.ordinary.larger)
  pay : (gapInventory C R).Refines P.working
  short : P.working.safeIntervalLength ≤ 1
  wide : 4 ≤ P.working.collarWindowConstant
  budget : ∀ t ∈ R.transitions, t.budget = 1
  gaps : GapTransitionsAtBands R
  empty : [] ∈ R.derivatives
  margin : GapMargin C R η
  distance : d.Margin η
  side : 2 * (price + 1) / η ≤ P.working.minimumSideWeight
  rate0 : 0 < rate
  angles : ∀ j, P.working.maximumJoinEpsilon j ≤ gapAngle C rate j
  rates : CommonFar A A.threshold
  tests : O.family.test = A.test
  within : ∃ hard, A.WithinWindowControls hard
  marks : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog
  cuts : PlannedCuts P O
  ready : ∃ H, CommonFar A H ∧ ResponseAtTargets O H
  growth : PacketLabelGrowth O.family O.evaluation (gapInventory C R) price
  lead0 : 0 ≤ lead
  jets : ∀ e : DeletedChild C, e.Prior d → ∀ w ∈ R.derivatives, e.JetAt O w rate lead
  angle : ∀ i, ε ≤ (O.family.test i).geometry.epsilon d.band
  low : 0 < ε

namespace ChildWindowBounds

variable (h : ChildWindowBounds V d R P O rate lead price η ε)

include h

theorem listed : d.transition ∈ P.working.transitions :=
  h.pay.2.2.2.2.2.2.1 _ (d.asked h.budget h.gaps)

theorem term (ht : d.transition ∈ P.working.transitions) :
    d.exponent ∈ (O.bounds.transition d.transition ht).truncation.terms := by
  rw [h.cuts.1]
  exact ((P.truncation d.transition ht).exact_terms _).mpr
    ⟨d.member, (d.negative.trans zero_lt_one).trans (P.truncation d.transition ht).deeper⟩

set_option maxHeartbeats 1300000 in
theorem parent :
    ∃ (B : ℝ) (H : RateThreshold m), 0 ≤ B ∧ CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).collar →
        ForwardTarget A H i z → lead + wedgeDelay m ≤ familyLead A i z →
        let x := (((O.family.test i).geometry.determination d.sign d.band).scale d.band z).re
        ∀ w ∈ R.derivatives, ‖((O.evaluation i).raw d.sign ⟨d.band.castSucc, 0⟩).jet w z‖ ≤
          B * Real.exp (-(d.exponent + 2 * η) * x) := by
  classical
  obtain ⟨M⟩ := h.regime
  obtain ⟨hard, within⟩ := h.within
  have pos := h.distance.1
  choose B H priceB common bound using fun w : ↥R.derivatives =>
    priorCollar (P := P) (O := O) M h.read h.positive h.domains subset_rfl h.pay h.short h.wide h.budget h.gaps
      h.empty h.margin pos h.side h.rate0 h.angles h.rates h.tests within h.marks h.cuts h.ready h.growth
      h.lead0 h.jets (mul_pos pos (collarFraction_pos h.low)) w.val w.property
  obtain ⟨G, cg, read⟩ := Series.exists_common_threshold_of_finite A H common
  obtain ⟨L, cl, large⟩ := collarLower O.family h.angle
  refine ⟨∑ w, B w, ⟨G.comparisons ++ L.comparisons⟩, Finset.sum_nonneg fun w _ => (priceB w).le,
    cg.append cl, ?_⟩
  intro i z hit target late x w hw
  let t : ↥R.derivatives := ⟨w, hw⟩
  have good := large i d.sign z hit ((O.ready_iff i _ _).mpr target.right.2.2)
  have nonneg : 0 ≤ x := packetTestScale_nonneg _ _ _ _ hit.1
  refine (bound t i z hit (read target.left.2.2 t) late).trans
    (mul_le_mul (Finset.single_le_sum (f := B) (fun u _ => (priceB u).le) (Finset.mem_univ _))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Finset.sum_nonneg fun u _ => (priceB u).le))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left good pos.le).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.distance.2.1]) nonneg)

#print axioms term
#print axioms parent

end ChildWindowBounds
end Hilbert16.CleanRoom.Route
