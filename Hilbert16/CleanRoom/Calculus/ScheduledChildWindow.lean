import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildLiteral
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # A window for the fixed negative children of one operand

The gap request has only the prescribed words and the fixed two
zero-prefix transitions at each band. Choose its frame at the smaller
of the native and frame ceilings. The same serving then covers every
smaller reading angle, independently of the transition budgets.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {D : PacketData K} {N : ℕ} {rate : ℝ}

def ChildWindowAt (V : ServedChart C) (K : PacketCore Tag F n b) (N : ℕ) (rate : ℝ)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∃ (bound : ℕ) (minimum : ℝ),
    IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧ 0 ≤ minimum ∧
    ∀ (reserve : ℝ) (reserve0 : 0 ≤ reserve), minimum ≤ reserve →
      ∀ back : ℝ, ∃ side : ℝ, ∀ R : PacketRequest m n k b,
        R.backstep ≤ back → R.derivatives ⊆ Hilbert16.OrdinaryPacketPackages.wordsUpTo N →
        bound ≤ R.jetOrder → bound ≤ R.taylorOrder → side ≤ R.minimumSideWeight →
        (∀ j, R.maximumJoinEpsilon j ≤ cap j) → closure R.ordinary.larger ⊆ zone →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι), A.InAngularRooms → V.carrier.Carries A →
          AnalyticLiteralReference A reserve reserve0 →
          ∀ (E : ∀ i, PacketEvaluation K (A.test i)) (bounds : DifferentiatedPacketBounds A E)
            (sign : Bool) (j : Fin m), j.val + 1 < m →
            ∀ (budget : ℝ) (ht : (⟨sign, j, 0, budget⟩ : TransitionRequest m) ∈ R.transitions),
              (bounds.transition _ ht).truncation.terms = (sourcePrefixTruncation K.tree sign j 0 budget).terms →
              ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
                (∀ c ∈ gate.comparisons, ∃ d ∈ A.threshold.comparisons, c.1 = d.1) ∧
                Cleanup.ZeroSubtreeChildDecay A E ⟨sign, j, 0, 0⟩
                  (sourcePrefixTruncation K.tree sign j 0 0).terms rate M gate

def ChildWindow (V : ServedChart C) (K : PacketCore Tag F n b) (N : ℕ) (rate : ℝ) : Prop :=
  ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ), ChildWindowAt V K N rate zone cap

set_option maxHeartbeats 3700000 in
theorem childWindow_atClass
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (reads : ReadsAtMarks (V.atPower p low high.le).carrier V.mark K)
    (carried : CarriedOn D V.chart V.power)
    {seq : FlagSequence F} (sat : Saturated seq)
    {model : PacketRequest m n k b} {cap ceiling : Fin m → ℝ} {near U : Set (ComplexSpace n)}
    {depth : RayDepth V.chart} {jets : ℕ} (real : RealNeighbourhood V.chart near)
    (opened : IsOpen U) (inU : Blueprint.complexify b ∈ U) (sub : U ⊆ model.ordinary.larger)
    (positive : ∀ j, 0 < ceiling j) (classAt : ∀ t : ℝ, 2 < t → t ≤ V.power → ∀ Q : PacketRequest m n k b,
      Q.jetOrder ≤ max model.jetOrder model.taylorOrder → Q.taylorOrder ≤ max model.jetOrder model.taylorOrder →
      (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
      WindowServesRoomsWith V.chart V.mark V.order t near depth jets Q)
    (selected : ChildJetSelectionAt D V.mark N rate model cap) :
    ChildWindowAt (V.atPower p low high.le) K N rate
      ((near ∩ U) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
      (fun j => min (cap j) (ceiling j) / 4) := by
  obtain ⟨lead, credit, lead0, credit0, cap0, serve⟩ := selected
  let angles j := min (cap j) (ceiling j)
  have pos (j : Fin m) : 0 < angles j := lt_min (cap0 j) (positive j)
  obtain ⟨step, step0, frame⟩ := frameLeadAtOrders model
    (area := near ∩ U) (inter_subset_right.trans sub) inter_subset_left positive (classAt V.power V.room le_rfl)
  let span := max step (lead + credit) + 1
  have early : step < span := (le_max_left _ _).trans_lt (lt_add_one _)
  have span0 := step0.trans_lt early
  let ambient := {z : ComplexSpace n | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}
  have openReal : IsOpen ambient :=
    V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have inReal : Blueprint.complexify b ∈ ambient := by
    simpa [ambient, Blueprint.complexify] using V.chart.ordinary_contains
  let zone := (near ∩ U) ∩ ambient
  have openZone : IsOpen zone := (real.opened.inter opened).inter openReal
  have centre : Blueprint.complexify b ∈ zone :=
    ⟨⟨real.contains, inU⟩, inReal⟩
  refine ⟨max jets (V.order + 2), span + step + 2, openZone, centre,
    fun j => div_pos (pos j) four_pos, by positivity, ?_⟩
  intro reserve reserve0 enough back
  have long : span + step + 1 < reserve := by linarith
  obtain ⟨Q, request, same, reserveBound, exactAngles, late, words, reply⟩ :=
    serve (back + reserve) pos (fun _ => min_le_left _ _)
  let W := Q.working
  let ref := W.familyAdmission Q.reserve Q.nonnegative
  obtain ⟨side, paid⟩ := frame ref same.jet same.taylor
    (fun j => (exactAngles j).trans_le (min_le_right _ _))
  refine ⟨side, ?_⟩
  intro R backLe subset jet taylor weight smaller inside ι A angular carries P E bounds sign j next budget ht terms
  obtain ⟨trial, covers, trialIn⟩ := exists_literalTrialRoom_of_compact R.ordinary openZone inside
  have fitsOrder : V.order ≤ R.taylorOrder - 2 := by omega
  have taylorOrder : R.taylorOrder - 2 + 2 = R.taylorOrder := Nat.sub_add_cancel (by omega)
  obtain ⟨control⟩ := carries.taylor
  have control' : OrdinaryTaylorControl A (R.taylorOrder - 2 + 2) := by rwa [taylorOrder]
  obtain ⟨base, κ, member, X, baseCommon, box, cover, start, slow, ordinary, ray, input⟩ :=
    literalTrialCover_inRoom (D := V.chart) (order := V.order) (near := near) (room := U)
      trial trialIn sat V.level_nonneg V.region reserve0 span0 step0 long _ fitsOrder A
      (fun x hx => covers (subset_closure hx)) carries.references control' P
  have inWorking : X.box ⊆ W.ordinary.larger := by
    unfold W
    rw [same.ordinary]
    exact box.trans sub
  have angularEarly : max lead 0 + Q.reserve < span := by
    rw [max_eq_left lead0]
    exact ((add_le_add_right reserveBound lead).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have join (l : Fin m) : 4 * R.maximumJoinEpsilon l ≤ W.maximumJoinEpsilon l := by
    unfold W
    rw [exactAngles]
    linarith [smaller l]
  let seed := fun i => Seed.onFrame background.symm logarithm.symm
    (E i).flagAtoms.toPacketFlagEvaluation ((E i).lift true C.firstBand)
  obtain ⟨germGate, common, germs⟩ := reads A angular carries seed
  exact childDecay_of_admittedLiteralWindowTrials (D := D) (prepared := Q) A bounds sign j next ht terms
    (background.trans V.background.symm) (logarithm.trans V.logarithm.symm) (fun h => carried.carries h)
    P member X base baseCommon cover input span0.le step0 le_rfl early angularEarly long
    ((add_le_add_left backLe reserve).trans_lt late) start slow ordinary ray
    (LeftSlack.blockShape_of_saturated sat) paid.startsAt weight join ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) high carries.side_power X.box_near inWorking
    (subset.trans words) reply germGate common germs

theorem childWindow_of_selection (windows : ChartWindowService V)
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (reads : ReadsAtMarks (V.atPower p low high.le).carrier V.mark K)
    (carried : CarriedOn D V.chart V.power)
    {seq : FlagSequence F} (sat : Saturated seq)
    (selected : ChildJetSelection D V.mark N rate) : ChildWindow (V.atPower p low high.le) K N rate := by
  obtain ⟨model, cap, read⟩ := selected
  obtain ⟨depth, ceiling, positive, through⟩ := windows.2
  obtain ⟨near, jets, real, classAt⟩ := through (max model.jetOrder model.taylorOrder)
  exact ⟨_, _, childWindow_atClass low high background logarithm reads carried sat real
    model.ordinary.larger_open (model.ordinary.closure_inside (subset_closure model.ordinary.contains_germ))
    subset_rfl (positive (max model.jetOrder model.taylorOrder)) classAt read⟩

theorem commonChildWindows {near : Set (ComplexSpace n)} (fixed : CommonFrameRooms V near)
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (reads : ReadsAtMarks (V.atPower p low high.le).carrier V.mark K)
    (carried : CarriedOn D V.chart V.power)
    {seq : FlagSequence F} (sat : Saturated seq)
    (selected : CommonChildSelections D V.mark rate) :
    ∃ zone cap, ∀ N, ChildWindowAt (V.atPower p low high.le) K N rate zone cap := by
  obtain ⟨U, cap, opened, inU, chooseAt⟩ := selected
  obtain ⟨real, _, depth, ceiling, positive, through⟩ := fixed
  refine ⟨(near ∩ U) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain},
    fun j => min (cap j) (ceiling j) / 4, fun N => ?_⟩
  obtain ⟨model, sub, read⟩ := chooseAt N
  obtain ⟨jets, classAt⟩ := through (max model.jetOrder model.taylorOrder)
  exact childWindow_atClass low high background logarithm reads carried sat real opened inU sub positive classAt read

#print axioms commonChildWindows
#print axioms childWindow_of_selection

end Hilbert16.CleanRoom.PositiveAnalytic
