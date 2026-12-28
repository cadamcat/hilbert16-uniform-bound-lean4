import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedChildDonor
import Hilbert16.CleanRoom.Calculus.AngularPreparedChildSelection
import Hilbert16.CleanRoom.Calculus.AngularPreparedEarlierFold
import Hilbert16.CleanRoom.Calculus.AngularPreparedLeafPrefix
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularSelectedDonorRead
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # A first-negative raw on its selected prepared path

The label is an earlier child of a finite selected exponent. Its
donor gives the value on the original seed, with a rate, lead and angle
chosen before the seed family. Source: 03-separation.tex:1053–1115,
1211–1265,1335–1427; 04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- Read the fixed earlier label on every marked seed at the selected
prepared answer. All constants here concern one finite label. -/
theorem exists_workingNegativeLabel_of_recordedSchedule
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (extra : Fin m → ℝ) (extra0 : ∀ j, 0 < extra j) (seedSide power : ℝ)
    (low : 2 < power) (high : power ≤ V.power) (p : Fin m) (hp : p.val + 1 < m)
    (a : ℝ) (earlier : a ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p a)
    (recorded : ∀ answer ∈ schedule.answers, [] ∈ (P.working answer).derivatives → RecordedCutoffContinuation V near D P answer) :
    let R₀ := P.working seed
    let ell := exponentCoordinates m ν
    ∃ (lead angle weight decay : ℝ), 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ S : ControlledHistoryFamily D R₀,
        D.uniform_forward_anchors.certified R₀ S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        PreparedWindowSeedControls V near S.family seedSide → ClockValuesAtMost S.family.threshold 0 →
        Nonempty (WorkingLabelRead S p ell a hp lead angle weight power decay) := by
  classical
  dsimp only
  let R₀ := P.working seed
  let ell := exponentCoordinates m ν
  let parent := schedule.parent
  obtain ⟨advance, clock, side, eps, advance0, clock0, bounds, joins, sameRoom, enter⟩ :=
    exists_workingPrefix_of_recordedSchedule V near D P tails regime cutoffs seed ν positive negative joinless extra extra0
      seedSide power low high schedule.prefixSchedule (fun k used word => recorded k (schedule.prefix_mem used) word)
  let R := P.working parent
  let O := R₀.ordinary
  have room : O.larger ⊆ R.ordinary.larger := by rw [sameRoom]
  have earlierOfEarlier (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) : c ∈ earlierChildSet C p ell (ell p) := by
    have below : c < a := hc.2
    exact ⟨hc.1, below.trans (show a < ell p from earlier.2)⟩
  have allZero (c : ℝ) (hc : c ∈ earlierChildSet C p ell (ell p)) :
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c) :=
    earlier_zeroSubtree_of_firstNegative positive negative p c hc.2
  obtain ⟨prior, pass⟩ := exists_workingEarlier_of_recordedSelections V near D P tails regime cutoffs parent p ell a hp O room
    eps extra (fun j => (bounds j).1) extra0 (fun j _ => (bounds j).2) joins clock side power clock0 low high
    schedule.earlier (fun c used => recorded _ (schedule.earlier_mem used) (schedule.earlier c used).phase)
    (fun c hc => allZero c (earlierOfEarlier c hc))
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if c : t ∈ earlierChildSet C p ell a then prior t c else ⟨1, 1, 0, one_pos, one_pos⟩
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have closed (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  obtain ⟨B, donorAnswer, _⟩ := PreparedPhaseSelection.exists_childContourOn V near D P parent p ell a hp
    schedule.donor (cutoffs schedule.donor.answer) eps extra
    (fun j => (bounds j).1) extra0 (fun j _ => (bounds j).2) fresh number
  obtain ⟨n, shift, weight, _, timed, donor⟩ := B.exists_workingDonor
    (donorAnswer.symm ▸ recorded _ schedule.donor_mem schedule.donor.phase) tails regime
    (allZero a earlier) O room closed clock side power clock0 low high
  refine ⟨advance + n.clock, n.angle / 2, weight + 3, n.precision, add_nonneg advance0 timed,
    half_pos n.positive_angle, n.positive_precision, ?_⟩
  intro S certified tracked seedFit clocks
  apply selectedWorkingLabelRead_of_donor_onSeed a hp R₀ R O clock side power 0 eps advance shift n.clock weight n.precision n.angle
    ?_ (enter S certified tracked seedFit clocks)
  intro Q state
  obtain ⟨N, Q', upgrades, firstTail, kept, earlierPaid⟩ := pass Q state
  have paid (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) : (number c).PaysWorking (upgrades c hc) := by
    simpa only [number, dite_eq_left hc] using earlierPaid c hc
  obtain ⟨M, J, T, D₁, D₂, U, secondTail, donorTail, _, measured, previous, geometry⟩ := donor Q' kept upgrades paid
  have align : CofinalRoomAdvance Q.source Q'.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl Q.source).on_working_prefix_tail firstTail
  refine ⟨M + N, J, T, D₁, D₂, U, ?_, donorTail, measured.1, measured.2.1, measured.2.2, ?_, geometry⟩
  · simpa only [Nat.add_assoc] using firstTail.trans secondTail
  · simpa only [zero_add] using align.trans previous

set_option maxHeartbeats 6500000 in
/-- Read the fixed earlier label on every marked seed at the selected
prepared answer. All constants here concern one finite label. -/
theorem PreparedWindowWordFrame.exists_workingNegativeLabelAtCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.answers.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt C (P.answers.working seed) ν)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.answers.working seed).retainedJoins = ∅)
    (extra : Fin m → ℝ) (extra0 : ∀ j, 0 < extra j) (seedSide power : ℝ)
    (low : 2 < power) (high : power ≤ P.chart.power) (p : Fin m) (hp : p.val + 1 < m)
    (a : ℝ) (earlier : a ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) :
    let R₀ := P.answers.working seed
    let ell := exponentCoordinates m ν
    ∃ (lead angle weight decay : ℝ), 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ S : ControlledHistoryFamily P.datum R₀,
        P.datum.uniform_forward_anchors.certified R₀ S →
        WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
        PreparedWindowSeedControls P.chart P.near S.family seedSide → ClockValuesAtMost S.family.threshold 0 →
        Nonempty (WorkingLabelRead S p ell a hp lead angle weight power decay) := by
  obtain ⟨schedule⟩ := P.answers.exists_negativeLabelSchedule seed ν fits joinless p hp a earlier
  obtain ⟨lead, angle, weight, decay, lead0, angle0, decay0, serve⟩ :=
    exists_workingNegativeLabel_of_recordedSchedule P.chart P.near P.datum P.answers
    (PreparedWindowWordFrame.trackedCertificatesOnTails P) P.regime cutoffs seed ν positive negative
    joinless extra extra0 seedSide power low high p hp a earlier schedule
    (fun answer _ word => PreparedWindowWordFrame.recordedCutoffContinuation P answer word)
  exact ⟨lead, angle, weight, decay, lead0, angle0, decay0, serve⟩

#print axioms exists_workingNegativeLabel_of_recordedSchedule
#print axioms PreparedWindowWordFrame.exists_workingNegativeLabelAtCutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
