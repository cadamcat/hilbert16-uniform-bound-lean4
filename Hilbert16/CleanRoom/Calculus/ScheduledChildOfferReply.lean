import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildFringe
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledChildOffer
import Hilbert16.CleanRoom.Calculus.ScheduledChildPriorWords
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindowBounds
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapReply
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # The selected reply on the covering family

Apply the estimates of the preceding children on this family,
then isolate the current exponent and propagate to the whole
fringe. The only angle used in the decay rate is the chosen one.
Source: `03-separation.tex:959–1115,1335–1374`, `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages
open JointGrowth JointGrowth.ReserveDraft JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : ServedChart K} {d : DeletedChild C} {rate lead η ε reserve : ℝ} {pos : 0 ≤ reserve}
  {cap : Fin m → ℝ} {U : Set (ComplexSpace n)} {N J : ℕ} {floor : ℝ → ℝ}
  {G : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 2400000 in
theorem DeletedChild.PriorWords.offer (prior : d.PriorWords V U cap rate N J floor lead)
    (regime : Nonempty (PacketRegimeWitness C)) (read : AtlasFarReads V.chart C.toPacketAtlas)
    (positive : C.tree.array.IsPositive) (domains : GapDomains C (closure W.ordinary.larger))
    (inside : closure W.ordinary.larger ⊆ U) (pay : (gapInventory C R).Refines W)
    (label : (d.sign, PacketLabel.child d.band 0 d.exponent) ∈ W.labels)
    (short : W.safeIntervalLength ≤ 1) (wide : 4 ≤ W.collarWindowConstant)
    (budget : ∀ t ∈ R.transitions, t.budget = 1) (gaps : GapTransitionsAtBands R)
    (empty : [] ∈ R.derivatives) (words : R.derivatives ⊆ wordsUpTo N)
    (margin : GapMargin C R η) (distance : d.Margin η)
    (jet : J ≤ W.jetOrder) (taylor : J ≤ W.taylorOrder)
    (side : 2 * (G (gapInventory C R) + 1) / η ≤ W.minimumSideWeight)
    (weight : floor W.backstep ≤ W.minimumSideWeight)
    (rate0 : 0 < rate) (angles : ∀ j, W.maximumJoinEpsilon j ≤ gapAngle C rate j)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ cap j)
    (lead0 : 0 ≤ lead) (enough : lead ≤ reserve) (low : 0 < ε) (angle : ε ≤ W.maximumJoinEpsilon d.band)
    {cuts : WorkingCuts C W}
    (reply : ∀ (ι : Type) (B : ControlledPacketTests F b (W.familyAdmission reserve pos) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (W.refines_familyAdmission pos) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i), ScalarReplyWithCutoffs A cuts seed G 0 0)
    (w) (hw : w ∈ R.derivatives) :
    d.Offer V ⟨W, reserve, pos⟩ w (η * collarFraction ε / 16) (lead + wedgeDelay m + 5) := by
  intro ι B A seed hard same angular held within marks rates joins
  obtain ⟨O, tests, _, planned, growth, far, named, ready, _⟩ :=
    gapReplyAtTests (V := V) reply B A seed same angular held
  have earlier := prior gaps pay words inside below jet taylor weight O within marks rates tests
    ⟨reserve, pos, enough, B, same, angular, held⟩
  let P := cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩
  have paid : ChildWindowBounds V d R P O rate lead (G (gapInventory C R)) η ε :=
    ⟨regime, read, positive, domains, pay, short, wide, budget, gaps, empty, margin, distance, side,
      rate0, angles, rates, tests, ⟨hard, within⟩, marks, planned, ⟨far, named, ready⟩, growth _ pay,
      lead0, earlier, fun i => by rw [tests, joins]; exact angle, low⟩
  exact ⟨O, tests, R, gaps, pay, paid.fringe label w hw⟩

#print axioms DeletedChild.PriorWords.offer

end Hilbert16.CleanRoom.Route
