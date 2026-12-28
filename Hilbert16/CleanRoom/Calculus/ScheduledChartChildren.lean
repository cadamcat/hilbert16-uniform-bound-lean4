import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChildList
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindow
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.ScheduledFullMarkedRate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The common child estimate on the selected analytic operands

Use the marked cleanup of each positive occurrence on its actual
datum. The frame at the wider power supplies the gap trials for
the shorter working power.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

theorem ScheduledSourcedChart.childWindow (old : ScheduledSourcedChart V near order Y)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    {p : ℝ} (low : 2 < p) (high : p < V.power) (N : ℕ) :
    ∃ rate, 0 < rate ∧ ChildWindow (V.atPower p low high.le) (Y e).core N rate := by
  obtain ⟨rate, rate0, selected⟩ :=
    childJetSelection (old.forward e) (old.data e).2.2.2.2 (old.prepared e positive)
      positive (old.law.zero_pruned e) (old.cleanup e positive).comparisonRate N
  have carried : CarriedOn (old.datum e) V.chart V.power := by
    unfold CarriedOn
    rw [old.carriers]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨rate, rate0, childWindow_of_selection old.law.windows low high (Y e).background_frame (Y e).logarithm_frame
    (ReadsAtMarks.atPower low high.le (old.law.reads.2 e)) carried old.context.regime.flag_saturated selected⟩

theorem ScheduledSourcedChart.childList (old : ScheduledSourcedChart V near order Y)
    (pick : Fin s → Fin v) (atSlot : ∀ i, (Y (pick i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive) (H : RegularOperation T coeff)
    {p : ℝ} (low : 2 < p) (high : p < V.power) (N : ℕ) :
    ∃ rate, 0 < rate ∧ ChildListWindow H (V.atPower p low high.le) N rate := by
  apply childListWindow H
  intro i
  rw [← atSlot i]
  exact old.childWindow (pick i) (by rw [atSlot i]; exact positive i) low high N

#print axioms ScheduledSourcedChart.childWindow
#print axioms ScheduledSourcedChart.childList

end Hilbert16.CleanRoom.Route
