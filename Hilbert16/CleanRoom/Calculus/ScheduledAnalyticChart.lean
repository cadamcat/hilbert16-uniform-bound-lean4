import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGeometry
/-! # The common chart of an analytic append

The analytic operation is evaluated after restricting the product
and fixing its common side power. The old marks and identifying
order apply on this power. Use the actual earlier histories of the
enlarged list to register its new replies on that chart.
Source: `04-calculus.tex:34–77,197–241,407–432,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)
open Hilbert16.CleanRoom.PositiveAnalytic

variable {Tag : Type} {m n k v s r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

theorem ScheduledSourcedChart.appendGeometry (old : ScheduledSourcedChart V near order Y)
    {Z : FrameAtom C} (geometry : ScheduledAtomOn V order Z) (i : Fin (v + 1)) :
    ScheduledAtomOn V order (Fin.snoc (α := fun _ => FrameAtom C) Y Z i) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact geometry
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact ⟨Subset.antisymm (old.law.inside j) (old.covers j), old.law.marks j,
      old.law.reads.2 j, old.law.coherent j, old.law.zero_pruned j⟩

set_option maxHeartbeats 4200000 in
theorem ScheduledSourcedChart.appendAnalyticData (old : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    {g : Fin (v + 1) → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → g e Q = g e R)
    (D : PreparedListAnswerData (V.atPower p low high) (Fin.snoc Y (analyticAtom H rm free)) g)
    (short : D.ShortWindows) (floors : D.UniformFloors)
    (base : NativeHead D shape (fun i =>
      (old.appendGeometry (analyticAtomOn old.law c input H rm free ordinary isContext isInput) i).domain.subset))
    (level : base.context.coherenceOrder = order) :
    ∃ area, Nonempty (ScheduledSourcedChart (V.atPower p low high) area order
      (Fin.snoc Y (analyticAtom H rm free))) := by
  let Z := analyticAtom H rm free
  let L : Fin (v + 1) → FrameAtom C := Fin.snoc Y Z
  have geometry : ScheduledAtomOn V order Z := analyticAtomOn old.law c input H rm free ordinary isContext isInput
  have all (i) : ScheduledAtomOn V order (L i) := old.appendGeometry geometry i
  have windows := old.law.windows.atPower low high
  obtain ⟨area, service⟩ := windows.preparedRooms
  let answers := floors.schedule
  have law : ScheduledPreparedFiniteListLaw (V.atPower p low high) area order L :=
    ⟨service, windows, old.law.background_marks, fun i => (all i).marks,
      ⟨ReadsAtMarks.atPower low high old.law.reads.1, fun i => ReadsAtMarks.atPower low high (all i).reads⟩,
      fun i => (all i).coherent, ⟨g, shape, answers, short, floors.announces (A := answers)⟩,
      fun i => (all i).domain.subset, fun i => (all i).pruned⟩
  have head : (L c.castSucc).core = C := by
    simp only [L, Fin.snoc_castSucc, isContext]
  exact ⟨area, scheduledChart_of_paid close operands law (fun i => (all i).domain.symm.subset)
    ⟨c.castSucc, head⟩ base.frame level base.receipts base.retained base.rate base.classes base.inputs
    shape answers short floors base.sources base.joinless⟩

end Hilbert16.CleanRoom.Route
