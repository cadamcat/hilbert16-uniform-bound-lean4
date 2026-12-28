import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFringes
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNegative
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledSideCollar
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
/-! # The parent jet at a good collar in the induction on children

The common delay accounts for all earlier bands at once. The
budget of the chosen transition is one, with a fixed margin on
the nonnegative children.
Source: `03-separation.tex:115–172,435–499,1335–1374`,
`04-calculus.tex:494–537,540–605`. -/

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
  {d : DeletedChild C} {rate lead price η δ : ℝ}

set_option maxHeartbeats 2600000 in
theorem priorCollar (regime : PacketRegimeWitness C) (read : AtlasFarReads V.chart C.toPacketAtlas)
    (positive : C.tree.array.IsPositive) (domains : GapDomains C U)
    (inside : closure P.working.ordinary.larger ⊆ U)
    (pay : (gapInventory C R).Refines P.working)
    (short : P.working.safeIntervalLength ≤ 1) (wide : 4 ≤ P.working.collarWindowConstant)
    (budget : ∀ t ∈ R.transitions, t.budget = 1) (gaps : GapTransitionsAtBands R)
    (empty : [] ∈ R.derivatives)
    (margin : GapMargin C R η) (pos : 0 < η) (side : 2 * (price + 1) / η ≤ P.working.minimumSideWeight)
    (rate0 : 0 < rate) (angles : ∀ j, P.working.maximumJoinEpsilon j ≤ gapAngle C rate j)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    {hard : FamilyControls m} (within : A.WithinWindowControls hard)
    (marks : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog)
    (cuts : PlannedCuts P O) (ready : ∃ H, CommonFar A H ∧ ResponseAtTargets O H)
    (growth : PacketLabelGrowth O.family O.evaluation (gapInventory C R) price)
    (lead0 : 0 ≤ lead)
    (jets : ∀ e : DeletedChild C, e.Prior d → ∀ w ∈ R.derivatives, e.JetAt O w rate lead)
    (tol : 0 < δ) (w) (hw : w ∈ R.derivatives) :
    ∃ (B : ℝ) (H : RateThreshold m), 0 < B ∧ CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).collar →
        H.Ready (A.test i).path z.re → lead + wedgeDelay m ≤ familyLead A i z →
        ‖((O.evaluation i).raw d.sign ⟨d.band.castSucc, 0⟩).jet w z‖ ≤
          B * Real.exp (δ * (O.family.test i).path.joinCost d.band z.re) := by
  have targets := earlierTargets ready gaps pay jets
  have negative := domains.negativeOn (P := P) (O := O) positive (subset_closure.trans inside)
    budget pay.2.2.1 rate0 angles tests targets
  obtain ⟨presence, estimates⟩ := domains.cleanupOn (P := P) (O := O) inside pay (fun t ht => (budget t ht).le)
    gaps margin pos side rates cuts ready growth negative
  obtain ⟨B, H, price, common, bound⟩ := sideCollar (p := d.band) (O := O) regime read rates tests
    within marks short wide (pay.2.2.1 empty) (pay.2.2.1 hw) (gapInventory_labels pay)
    (inside.trans (domains.coefficients true)) presence lead0 (earlierGaps estimates hw) tol
  exact ⟨B, H, price, common, fun i => bound i d.sign⟩

#print axioms priorCollar

end Hilbert16.CleanRoom.Route
