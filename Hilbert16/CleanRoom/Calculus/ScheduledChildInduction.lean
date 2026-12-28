import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChildOffering
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelections
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedJets
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedRemainder
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideAtlas
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The estimates of all original negative children

Induct over the original bands and exponents, simultaneously
for every smaller side power. At each step a covering family
at an intermediate power uses the preceding estimates for all
finite sets of words. Its fixed angle and the original exponent
gap supply one rate at the target, independent of the order.
Source: `03-separation.tex:1053–1115,1207–1255,1335–1374`,
`04-calculus.tex:34–77,223–231,407–429,494–537,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft.PreparedListAnswerData

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {order : ℕ}
  {Y : Fin v → FrameAtom K} {near : ℕ → Set (ComplexSpace n)}

set_option maxHeartbeats 2300000 in
theorem ScheduledSourcedChart.liveWordsBelow (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    {area : Set (ComplexSpace n)} (common : CommonFrameRooms V area)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (d : DeletedChild (Y e).core) (prior : ∀ f : DeletedChild (Y e).core, f.Prior d → f.AllWords V)
    {p : ℝ} (low : 2 < p) (high : p < V.power) :
    d.LiveWords (V.atPower p low high.le) := by
  obtain ⟨real, _, ray, ceiling, pos, through⟩ := common
  obtain ⟨O, cap, rate, cap0, below, rate0, serve⟩ :=
    childOfferings H.floors H.shape e (H.datum e) positive (H.sideAtlas close operands e positive) d prior pos
  have carried : CarriedOn (H.datum e) V.chart V.power := by
    unfold CarriedOn
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩
  have opened : IsOpen (childZone V area O) :=
    (real.opened.inter O.larger_open).inter (V.chart.ordinaryDomain_open.preimage
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
  have inside : Blueprint.complexify b ∈ childZone V area O :=
    ⟨⟨real.contains, O.closure_inside (subset_closure O.contains_germ)⟩, by
      simpa [Blueprint.complexify] using V.chart.ordinary_contains⟩
  refine ⟨childZone V area O, fun j => cap j / 4, rate, opened, inside,
    fun j => div_pos (cap0 j) four_pos, rate0, ?_⟩
  intro w _ _
  refine DeletedChild.Offering.atPower (depth := ray) (serve w) low high
    ((Y e).background_frame.trans V.background.symm) ((Y e).logarithm_frame.trans V.logarithm.symm)
    carried le_rfl H.context.regime.flag_saturated real.opened pos below ?_
  intro B
  obtain ⟨jets, ready⟩ := through B
  exact ⟨jets, ready V.power V.room le_rfl⟩

theorem SourcedAtPowers.childWords (H : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive) (d : DeletedChild (Y e).core) :
    ∀ p : ℝ, ∀ low : 2 < p, ∀ high : p < V.power, d.AllWords (V.atPower p low high.le) := by
  refine DeletedChild.induction (P := fun f => ∀ p : ℝ, ∀ low : 2 < p, ∀ high : p < V.power,
    f.AllWords (V.atPower p low high.le)) ?_ d
  intro f prior p low high
  obtain ⟨t, more, less⟩ := exists_between high
  have lo := low.trans more
  obtain ⟨_, ⟨old⟩⟩ := H.charts t lo less.le
  obtain ⟨_, fixed⟩ := H.common
  have live := old.liveWordsBelow close operands (fixed.atPower lo less.le) e positive f
    (fun g lt => prior g lt t lo less) low more
  obtain ⟨_, ⟨here⟩⟩ := H.charts p low high.le
  exact f.allWords ((here.cleanup e positive).deletedValue positive (here.law.zero_pruned e) f) live

theorem SourcedAtPowers.scalarBelow (H : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive) :
    ScalarGeometry (V.atPower p low high.le) (Y e).core := by
  obtain ⟨_, ⟨here⟩⟩ := H.charts p low high.le
  exact here.scalarGeometry_of_children e positive
    (gapChildren_of_allWords fun d => H.childWords close operands e positive d p low high)

#print axioms ScheduledSourcedChart.liveWordsBelow
#print axioms SourcedAtPowers.childWords
#print axioms SourcedAtPowers.scalarBelow

end Hilbert16.CleanRoom.Route
