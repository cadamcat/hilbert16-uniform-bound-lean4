import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.SelectedBoundedBandReads
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite scheduled equation and inside-side services
Source: 03-separation.tex:91–147,191–205; 04-calculus.tex:34–77,95–122,795–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

/-- Read the weighted jets and the owning seam of the same selected
bounded angular reply, at its fixed physical lead. -/
theorem angularAdmittedWindowReads_of_selectedReply
    {C K : PacketCore Tag F n b} {R V : PacketRequest m n k b} {lead : ℝ}
    (answer : ∀ {ι : Type} (A : ControlledPacketTests F b V ι)
      (seed : ∀ i, PacketFlagEvaluation K (A.test i)) {hard : FamilyControls m},
      A.WithinWindowControls hard → ChartCarries C power A → (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
      ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧ TargetAngularPacketBoundsAfter R lead O (some lead)) :
    AngularAdmittedWindowReadsLed K C power mark R V lead := by
  intro ι A seed hard within _ carries marks rates
  obtain ⟨O, keeps, bounds⟩ := answer A seed within carries marks rates
  obtain ⟨M, p, M0, p0, read⟩ := bandReads_of_selectedAngularBoundsUsing (fixed := true) keeps bounds
  refine ⟨M, p, M0, p0, fun weight ε hε => ?_⟩
  obtain ⟨far, _, _, common, estimate⟩ := read weight ε hε
  refine ⟨far, common, fun i sign j z clear past target => ?_⟩
  have after : (A.test i).workingAnchor - (V.backstep - lead) < z.re := by linarith
  exact estimate i sign j z clear after ⟨after.le, target.2.1, target.2.2⟩

/-- Read the stored bounded response well past the literal restriction
of the admitted reference. -/
theorem angularPreparedWindowReads_of_selectedReply
    {C K : PacketCore Tag F n b} {R V : PacketRequest m n k b} {lead reserve total : ℝ} {reserve0 : 0 ≤ reserve}
    (padded : lead + reserve ≤ total)
    (answer : ∀ {ι : Type} (B : ControlledPacketTests F b (V.familyAdmission reserve reserve0) ι)
      (A : ControlledPacketTests F b V ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i)) {hard : FamilyControls m},
      (∀ i, A.test i = (B.test i).weaken (V.refines_familyAdmission reserve0)) →
      B.InAngularRooms → ChartCarries C power B → A.WithinWindowControls hard →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
      ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧ TargetAngularPacketBoundsAfter R lead O (some lead)) :
    AngularPreparedWindowReadsLed K C power mark R V reserve reserve0 total := by
  intro ι B A seed hard reads angular carries within marks rates
  obtain ⟨O, keeps, bounds⟩ := answer B A seed reads angular carries within marks rates
  obtain ⟨M, p, M0, p0, read⟩ := bandReads_of_selectedAngularBoundsUsing (fixed := true) keeps bounds
  refine ⟨M, p, M0, p0, fun weight ε hε => ?_⟩
  obtain ⟨far, _, _, common, estimate⟩ := read weight ε hε
  refine ⟨far, common, fun i sign j z clear past target => ?_⟩
  change (A.test i).workingAnchor - (V.backstep + reserve) + total < z.re at past
  have after : (A.test i).workingAnchor - (V.backstep - lead) < z.re := by linarith
  exact estimate i sign j z clear after ⟨after.le, target.2.1, target.2.2⟩

/-- Put the exact finite equation reads and the selected frame reads in
one window branch service, with a bound on the two physical leads. -/
theorem preparedWindowBranchServices_of_selectedReads (Q : PacketRequest m (n + q) k (Fin.append b u))
    (shape : LeftSlack.BlockShape F) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    (order7 : 7 ≤ order)
    (requests : Fin q → PacketRequest m (n + q) k (Fin.append b u))
    (into : ∀ c, Q.Refines (requests c))
    (retained : ∀ c j, j ∈ Q.retainedJoins → (requests c).maximumJoinEpsilon j = Q.maximumJoinEpsilon j)
    (rooms : Fin q → Set (ComplexSpace (n + q))) (roomJets : Fin q → ℕ) (sides backs leads : Fin q → ℝ)
    (opened : ∀ c, IsOpen (rooms c)) (base : ∀ c, complexify (Fin.append b u) ∈ rooms c)
    (backs0 : ∀ c, 0 ≤ backs c) (leads0 : ∀ c, 0 ≤ leads c)
    (reserve : Fin q → ℝ) (reserve0 : ∀ c, 0 ≤ reserve c) (paid : ∀ c, reserve c ≤ leads c)
    (angular : ∀ c, AngularPreparedWindowReadsLed (S.tuple.core c) W.chart power mark Q (requests c)
      (reserve c) (reserve0 c) (leads c))
    (frames : ∀ c, WindowServesStartsAt W.chart mark order power (rooms c) (roomJets c)
      ((requests c).familyAdmission (reserve c) (reserve0 c)) (sides c) (backs c))
    {near₀ : Set (ComplexSpace (n + q))} {jets₀ : ℕ} {side₀ lead₀ : ℝ}
    (open₀ : IsOpen near₀) (base₀ : complexify (Fin.append b u) ∈ near₀) (lead₀0 : 0 ≤ lead₀)
    (first : WindowServesRequestAt W.chart mark order power near₀ jets₀ (jointReadRequest Q) side₀ lead₀)
    {insideRequest : PacketRequest m (n + q) k (Fin.append b u)}
    (insideBack : Q.backstep ≤ insideRequest.backstep) (insideOrder : 7 ≤ insideRequest.taylorOrder)
    (insideAngles : ∀ j, Q.maximumJoinEpsilon j ≤ insideRequest.maximumJoinEpsilon j)
    {nearI : Set (ComplexSpace (n + q))} {jetsI : ℕ} {sideI leadI : ℝ}
    (openI : IsOpen nearI) (baseI : complexify (Fin.append b u) ∈ nearI)
    (side : WindowServesRequestAt W.chart mark order power nearI jetsI insideRequest sideI leadI) :
    ∃ service : PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer
      (max (∑ c, leads c) leadI + 1) (max ((∑ c, backs c) + lead₀) leadI) Q,
      service.equationRoom = ((jointReadRequest Q).ordinary.larger ∩ near₀) ∩
        (⋂ c, (requests c).ordinary.larger ∩ rooms c) ∧
      service.equationJets = jets₀ + ∑ c, roomJets c ∧
      service.sideRoom = insideRequest.ordinary.larger ∩ nearI ∧ service.sideJets = max jetsI 7 := by
  let equationRoom (c : Fin q) := (requests c).ordinary.larger ∩ rooms c
  have roomOpen (c : Fin q) : IsOpen (equationRoom c) := (requests c).ordinary.larger_open.inter (opened c)
  have roomBase (c : Fin q) : complexify (Fin.append b u) ∈ equationRoom c :=
    ⟨(requests c).ordinary.closure_inside (subset_closure (requests c).ordinary.contains_germ), base c⟩
  obtain ⟨weightR, joins, joins0, equation⟩ := first.bandReads_at (fun c => S.tuple.core c) Q lead₀0
    (room := equationRoom) roomJets leads leads0 backs backs0 (fun c => by
      refine ⟨sides c, fun j => (requests c).maximumJoinEpsilon j / 4, ?_, ?_⟩
      · intro j
        refine ⟨div_pos ((requests c).maximumJoinEpsilon_positive j) four_pos, fun held => ?_⟩
        rw [← retained c j held]
        linarith [(requests c).maximumJoinEpsilon_positive j]
      · exact WindowServesStartsAt.bandReadAt_of_preparedWindowControls ((S.tuple.background c).trans W.background.symm)
          ((S.tuple.logarithm c).trans W.logarithm.symm) (into c) (paid c) (angular c) (frames c) (backs0 c) shape)
  have insideAtQ : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon sideI leadI
      (max jetsI 7) insideRequest.backstep (insideRequest.ordinary.larger ∩ nearI) := by
    intro n₁ b₁ R₁ ι A weight angles jet taylor back angular explicit inner less powers near X fits
    exact side.insideSide insideOrder order7 weight0 strict top low A weight
      (fun j => (angles j).trans (insideAngles j)) jet taylor back angular explicit inner less powers X fits
  refine ⟨{
    equationSide := weightR
    equationBack := (∑ c, backs c) + lead₀
    equationLead := ∑ c, leads c
    equationJoins := joins
    equationJets := jets₀ + ∑ c, roomJets c
    equationRoom := ((jointReadRequest Q).ordinary.larger ∩ near₀) ∩ ⋂ c, equationRoom c
    equationOpen := ((jointReadRequest Q).ordinary.larger_open.inter open₀).inter (isOpen_iInter_of_finite roomOpen)
    equationBase := ⟨⟨(jointReadRequest Q).ordinary.closure_inside
      (subset_closure (jointReadRequest Q).ordinary.contains_germ), base₀⟩, mem_iInter.mpr roomBase⟩
    equationAngles := joins0
    equationReads := equation
    sideWeight := sideI
    sideLead := leadI
    sideBackstep := insideRequest.backstep
    sideJets := max jetsI 7
    sideRoom := insideRequest.ordinary.larger ∩ nearI
    sideOpen := insideRequest.ordinary.larger_open.inter openI
    sideBase := ⟨insideRequest.ordinary.closure_inside (subset_closure insideRequest.ordinary.contains_germ), baseI⟩
    sideReads := insideAtQ
    sideFits := insideBack
    equationBackFits := le_max_left _ _
    sideLeadFits := le_max_right _ _
    equationSpan := (le_max_left _ _).trans_lt (lt_add_one _)
    sideSpan := (le_max_right _ _).trans_lt (lt_add_one _) }, rfl, rfl, rfl, rfl⟩

#print axioms preparedWindowBranchServices_of_selectedReads
#print axioms angularAdmittedWindowReads_of_selectedReply
#print axioms angularPreparedWindowReads_of_selectedReply

end Hilbert16.CleanRoom
