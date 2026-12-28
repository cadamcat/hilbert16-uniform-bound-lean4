import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowSelectedEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNegative
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapReply
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedGaps
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The angular estimates on the actual scalar reply

The gap transitions, requested words and the scalar growth for those
items suffice. The inside estimate uses the cleaned gaps one fixed
distance before the points it estimates. The reference reserve is
charged only when passing back to the original chart family.
Source: `03-separation.tex:91–147,191–205,1335–1374`,
`04-calculus.tex:34–77,223–231,494–605,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g} {G : PacketRequest m n k b → ℝ}
  {rate lead delay η reserve total : ℝ} {pos : 0 ≤ reserve}

def GapInterior (K : PacketCore Tag F n b) (delay : ℝ) : Prop :=
  ∀ {R W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A seed),
    O.family.test = A.test → (∃ h, A.WithinWindowControls h) → CommonFar A A.threshold →
    W.safeIntervalLength ≤ 1 → 4 ≤ W.collarWindowConstant → [] ∈ R.derivatives → (gapInventory K R).Refines W →
    (∀ s, closure W.ordinary.larger ⊆ (K.coefficient s 0).domain) →
    ZeroPrefixPresence O → ∀ lead : ℝ, 0 ≤ lead →
    ZeroPrefixGapsOn R O (fun i z => lead ≤ familyLead A i z) →
    ZeroPrefixJetBoundsInside R O (lead + delay) ∧ ZeroPrefixJetLimitsInside R O (some (lead + delay)) ∧
      ZeroPrefixFreeDecayInside R O (some (lead + delay))

def GapChildrenAt (K : PacketCore Tag F n b) (V : ServedChart C)
    (R W : PacketRequest m n k b) (rate lead : ℝ) (r : ℝ) (positive : 0 ≤ r) : Prop :=
  ∀ {ι : Type} (B : ControlledPacketTests F b (W.familyAdmission r positive) ι)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i))
    {hard : FamilyControls m}, (∀ i, A.test i = (B.test i).weaken (W.refines_familyAdmission positive)) →
    B.InAngularRooms → ChartCarries V.chart V.power B → A.WithinWindowControls hard →
    (∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) → CommonFar A A.threshold →
    ∀ O : FlagPacketResponse A seed, O.family.test = A.test →
      (∃ far, CommonFar A far ∧ ResponseAtTargets O far) → TargetChildJets O R rate lead

set_option maxHeartbeats 2700000 in
theorem GapDomains.angular (domains : GapDomains K U)
    (positive : K.tree.array.IsPositive) (inside : closure W.ordinary.larger ⊆ U)
    (pay : (gapInventory K R).Refines W) (short : W.safeIntervalLength ≤ 1)
    (wide : 4 ≤ W.collarWindowConstant)
    (gaps : GapTransitionsAtBands R) (budget : ∀ t ∈ R.transitions, t.budget = 1)
    (empty : [] ∈ R.derivatives) (margin : GapMargin K R η) (η0 : 0 < η)
    (side : 2 * (G (gapInventory K R) + 1) / η ≤ W.minimumSideWeight)
    (rate0 : 0 < rate) (angles : ∀ j, W.maximumJoinEpsilon j ≤ gapAngle K rate j)
    (lead0 : 0 ≤ lead) (delay0 : 0 ≤ delay) (pad : lead + delay + reserve ≤ total)
    (children : GapChildrenAt K V R W rate lead reserve pos) (interior : GapInterior K delay)
    {cuts : WorkingCuts K W}
    (reply : ∀ (ι : Type) (B : ControlledPacketTests F b (W.familyAdmission reserve pos) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (W.refines_familyAdmission pos) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), ScalarReplyWithCutoffs A cuts seed G 0 0) :
    AngularPreparedWindowReadsLed K V.chart V.power V.mark R W reserve pos total := by
  apply angularPreparedWindowReads_of_selectedReply pad
  intro ι B A seed hard same angular held within marks rates
  obtain ⟨O, tests, keeps, planned, growth, far, named, ready, _⟩ :=
    gapReplyAtTests (V := V) reply B A seed same angular held
  have decay := children B A seed same angular held within marks rates O tests ⟨far, named, ready⟩
  let P := cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩
  have paid := domains.negative (P := P) (O := O) positive (subset_closure.trans inside)
    budget pay.2.2.1 rate0 angles tests decay
  obtain ⟨presence, estimates⟩ := domains.cleanup (P := P) (O := O) inside pay (fun t ht => (budget t ht).le)
    gaps margin η0 side rates planned ⟨far, named, ready⟩ (growth _ pay) lead0 paid
  obtain ⟨bound, limit, free⟩ := interior O tests ⟨hard, within⟩ rates short wide empty pay
    (fun s => inside.trans (domains.coefficients s)) presence lead lead0 estimates
  exact ⟨O, keeps, angularOfGapInterior presence (inside.trans (domains.coefficients true))
    estimates (add_nonneg lead0 delay0) (le_add_of_nonneg_right delay0) bound limit free⟩

#print axioms GapDomains.angular

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
