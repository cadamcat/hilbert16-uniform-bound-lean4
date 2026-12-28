import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedMemberWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedProbeClasses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedSchedule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeKeys
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeSchedule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The finite analytic probes on the selected operand chart

Use the positive readings at the selected occurrences. Their working
orders determine the frame rooms before the common reserve and the
angle bound are chosen. The probes keep the same cuts when fitting
the ordinary box, so they serve all control choices on that box.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,417–429,494–537,623–652,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

theorem ScheduledSourcedChart.positiveOperands (old : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (pick : Fin s → Fin v) (atSlot : ∀ i, (Y (pick i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive) (i : Fin s) :
    ∃ (D : PacketData (T.core i)) (paths : RoomComplexPathSupply (T.core i) D),
      SelectedBoundedPreparedRepliesInReservedClasses D paths V.mark ∧
      FullForwardData D ∧ CarriedOn D V.chart V.power := by
  have pos : (Y (pick i)).core.tree.array.IsPositive := by rw [atSlot]; exact positive i
  rw [← atSlot i]
  refine ⟨old.datum _, old.paths _, old.equationReplies close operands _ pos, (old.data _).2.2.2.2, ?_⟩
  unfold CarriedOn
  rw [old.carriers]
  exact ⟨rfl, rfl, rfl⟩

theorem chart_probe_representatives (service : ChartWindowService V) :
    ∃ depth : RayDepth V.chart, ∀ R : PacketRequest m n k b,
      ∃ (W : PacketRequest m n k b) (room : Set (ComplexSpace n)) (jets : ℕ),
        R.SameBeforeCeiling W ∧ IsOpen room ∧ Blueprint.complexify b ∈ room ∧
          WindowServesRoomsWith V.chart V.mark V.order V.power room depth jets W := by
  obtain ⟨depth, cap, pos, through⟩ := service.2
  refine ⟨depth, fun R => ?_⟩
  let bound := max R.jetOrder R.taylorOrder
  let W := { R with maximumJoinEpsilon := cap bound, maximumJoinEpsilon_positive := pos bound }
  obtain ⟨U, jets, room, read⟩ := through bound
  exact ⟨W, U, jets, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    room.opened, room.contains, read V.power V.room le_rfl W (le_max_left _ _) (le_max_right _ _) (fun _ => le_rfl)⟩

set_option maxHeartbeats 4100000 in
theorem ScheduledSourcedChart.analyticProbes (old : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (pick : Fin s → Fin v) (atSlot : ∀ i, (Y (pick i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive) (H : RegularOperation T coeff)
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    {Key : Type} [Fintype Key] (base items : Key → PacketRequest m n k b) :
    ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ key (O Q : PacketRequest m n k b), O.retainedJoins = (base key).retainedJoins →
        (items key).SameListItems Q → Q.derivatives = (items key).derivatives →
        (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
        bound ≤ O.jetOrder → max (V.order + 2) bound ≤ O.taylorOrder →
        ∀ slack : ℝ, 0 ≤ slack →
        ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
          settled.backstep = O.backstep ∧
          ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep + slack →
            closure W.ordinary.larger ⊆ zone →
            AnalyticOperandReadsOnReference (V.atPower p low high.le) H W Q W.ordinary.larger reserve reserve0 := by
  classical
  let chart := V.atPower p low high.le
  choose D paths native full carried using old.positiveOperands close operands pick atSlot positive
  let probe := fun key => { items key with ordinaryDomainRequirements := [] }
  obtain ⟨nominal, selected, _, ceiling, lead, credit, _, _, _, cap0, _, _, _, reply, coverage⟩ :=
    exists_admittedAnalyticCleanupProbeClasses H base probe
      (fun _ _ h => (List.not_mem_nil h).elim) D paths native
  obtain ⟨depth, available⟩ := chart_probe_representatives old.law.windows
  choose rep room jets fixed opened germ serve using fun i => available (selected i)
  let keys : Finset (Fin s × Key) := Finset.univ
  have reads (i : Fin s) : ReadsAtMarks chart.carrier chart.mark (T.core i) := by
    rw [← atSlot i]
    exact ReadsAtMarks.atPower low high.le (old.law.reads.2 (pick i))
  obtain ⟨reserve, reserve0, bound, pos, prepare⟩ :=
    exists_admittedAnalyticOperandReads_of_reservedFrames H chart (power := V.power) high
      (depth := depth) (keys := keys) rep room jets (fun i _ => serve i)
      (fun i _ => opened i) (fun i _ => germ i) D paths nominal selected credit ceiling
      (fun i _ => cap0 i) lead (fun i _ => fixed i) (fun i _ => reply i)
      (fun i => (T.background i).trans V.background.symm)
      (fun i => (T.logarithm i).trans V.logarithm.symm) full
      (fun i _ {_} _ h => (carried i).carries h) reads
  let ambient := analyticProbeRoom keys rep room
  have openRoom : IsOpen ambient := analyticProbeRoom_open keys rep room (fun i _ => opened i)
  have centre : Blueprint.complexify b ∈ ambient := analyticProbeRoom_contains keys rep room (fun i _ => germ i)
  let realRoom := {z : ComplexSpace n | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}
  have openReal : IsOpen realRoom :=
    V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have inReal : Blueprint.complexify b ∈ realRoom := by
    simpa [realRoom, Blueprint.complexify] using V.chart.ordinary_contains
  let zone := (ambient ∩ realRoom) ∩ Metric.ball (Blueprint.complexify b) (admissionRadius H)
  refine ⟨zone, _, bound, reserve, reserve0, (openRoom.inter openReal).inter Metric.isOpen_ball,
    ⟨⟨centre, inReal⟩, Metric.mem_ball_self (admissionRadius_pos H)⟩, pos,
    fun key O Q joins same words held jet taylor slack slack0 => ?_⟩
  have requested : AnalyticProbeKeysFit H keys nominal (base key) (items key) := coverage key
  obtain ⟨idx, present, retained, paid, cuts⟩ := requested.of_sameListItems H joins same words
  obtain ⟨settled, before, later, back, read⟩ :=
    prepare idx present O Q retained paid cuts held jet taylor slack slack0
  refine ⟨settled, before, later, back, fun W controls short fit => ?_⟩
  exact admittedAnalyticOperandReads_of_compactProbeRoom H chart keys rep room (fun i _ => opened i) W.ordinary
    (fit.trans inter_subset_left) (subset_closure.trans (fit.trans (inter_subset_right.trans Metric.ball_subset_closedBall)))
    old.context.regime.flag_saturated (read W controls short)

#print axioms ScheduledSourcedChart.positiveOperands
#print axioms chart_probe_representatives
#print axioms ScheduledSourcedChart.analyticProbes

end Hilbert16.CleanRoom.Route
