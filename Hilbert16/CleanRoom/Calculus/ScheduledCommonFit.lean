import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseWindows
import Hilbert16.CleanRoom.Calculus.ScheduledChildList
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindow
import Hilbert16.CleanRoom.Calculus.ScheduledCommonWords
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPlainGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledWordProbes
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Common analytic geometry from the scalar comparisons

Use the zero-prefix window and the deleted children on the original
chart. Only the finite orders, physical starts and side weights
are then needed at a new derivative order.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)

theorem commonBandwiseFit (words : ∃ U cap, ∀ N, WordProbesAt H V N U cap)
    (children : ∃ rate, 0 < rate ∧ ∃ zone cap, ∀ N, ChildListWindowAt H V N rate zone cap) :
    ∃ f : ∀ N, BandwiseFit c₀ input H rm V G N, BandwiseFit.UniformGeometry f := by
  obtain ⟨_, _, window⟩ := words
  obtain ⟨_, pos, _, _, negative⟩ := children
  choose f zone cap cost using fun N => BandwiseWindowsAt.fitted (G := G) c₀ input H rm
    (bandwiseWindowsAt H (window N) pos (negative N))
  exact ⟨f, fun N M => ⟨(zone N).trans (zone M).symm, (cap N).trans (cap M).symm,
    (cost N).trans (cost M).symm⟩⟩

theorem commonFit_of_scalar (fixed : CommonFrameRooms V near)
    {p : ℝ} (low : 2 < p) (high : p < V.power)
    {seq : FlagSequence F} (sat : Saturated seq) (reads : ∀ e, ReadsAtMarks V.carrier V.mark (T.core e))
    (gaps : ∀ e, CommonGapSelections (T.core e) V)
    (children : ∀ e, ∃ (D : PacketData (T.core e)) (rate : ℝ), 0 < rate ∧
      CarriedOn D V.chart V.power ∧ CommonChildSelections D V.mark rate) :
    ∃ f : ∀ N, BandwiseFit c₀ input H rm (V.atPower p low high.le) G N, BandwiseFit.UniformGeometry f := by
  have plain := commonPlainWindows T.core fixed (fun e => (T.background e).trans V.background.symm)
    (fun e => (T.logarithm e).trans V.logarithm.symm) gaps (LeftSlack.blockShape_of_saturated sat)
  refine commonBandwiseFit c₀ input H rm (commonWordProbes H low high plain sat reads)
    (commonChildListWindows H ?_)
  intro e
  obtain ⟨D, rate, pos, carried, selected⟩ := children e
  exact ⟨rate, pos, commonChildWindows fixed low high (T.background e) (T.logarithm e)
    (ReadsAtMarks.atPower low high.le (reads e)) carried sat selected⟩

#print axioms commonBandwiseFit
#print axioms commonFit_of_scalar

end Hilbert16.CleanRoom.PositiveAnalytic
