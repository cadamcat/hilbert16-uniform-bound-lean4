import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticProbes
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSettledSelection
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The cleanup controls for one analytic append

Fix the finite inventory of the new occurrence. Its selected probes
give a common neighborhood, angular ceiling and reserve. Once the old
working answer is chosen, impose the free angles and the side guard
on that very answer, keeping its backstep fixed.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Route
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)

def AnalyticWindows (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ) : Prop :=
  ∀ base ask : PacketRequest m n k b,
    ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ O Q : PacketRequest m n k b, O.retainedJoins = base.retainedJoins →
        ask.SameListItems Q → Q.derivatives = ask.derivatives →
        (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
        bound ≤ O.jetOrder → bound ≤ O.taylorOrder → closure O.ordinary.larger ⊆ zone →
        ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j),
          PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
            (settledControls O side angle pos) Q reserve reserve0

set_option maxHeartbeats 2800000 in
theorem _root_.Hilbert16.CleanRoom.Route.ScheduledSourcedChart.analyticWindows
    (old : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (atSlot : ∀ i, (Y (input i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    {p : ℝ} (low : 2 < p) (high : p < V.power) :
    AnalyticWindows c₀ input H rm (V.atPower p low high.le) G := by
  intro base ask
  obtain ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, use⟩ :=
    old.analyticProbes close operands input atSlot positive H low high
      (fun _ : Unit => base) (fun _ => ask)
  refine ⟨zone, cap, max (V.order + 2) bound, reserve, reserve0, opened, centre, pos, ?_⟩
  intro O Q joins same words held jet taylor fit
  obtain ⟨W, before, later, back, read⟩ :=
    use () O Q joins same words held ((le_max_right _ _).trans jet) taylor 0 le_rfl
  let weight := analyticSideWeight H rm (fun o => Option.elim o c₀ input) G Q
  let D := W.raiseSideWeight weight
  have raised : W.Refines D := (W.growthExtension_raiseSideWeight weight).refines
  have fixed : W.SameBeforeCeiling D :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have advance : LaterRequestExtension O D := ⟨later.1.trans raised, later.2⟩
  refine ⟨D.minimumSideWeight, D.maximumJoinEpsilon, D.maximumJoinEpsilon_positive, ?_⟩
  rw [settledControls_eq_of_later (before.trans fixed) advance back]
  refine ⟨le_max_right _ _, D.ordinary.larger, subset_rfl, read D (refines_iff.mp raised).1 ?_ ?_⟩
  · exact back.le.trans (le_add_of_nonneg_right le_rfl)
  · exact (closure_mono (refines_iff.mp advance.1).1.larger).trans fit

#print axioms Hilbert16.CleanRoom.Route.ScheduledSourcedChart.analyticWindows

end Hilbert16.CleanRoom.PositiveAnalytic
