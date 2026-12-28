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
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticProbes
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.ScheduledWordWindow
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The finite collection of analytic word probes

The possible lists of words up to a fixed length and the possible
subsets of retained joins are finite. A single ordinary neighborhood,
reserve, order and ceiling therefore suffice for the zero-prefix
window. No other items of a subsequent request occur in this choice.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Route
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

def WordProbesAt (H : RegularOperation T coeff) (V : ServedChart C) (N : ℕ)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∃ (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
    IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
    ∀ O Q : PacketRequest m n k b, Q.derivatives.sup List.length ≤ N →
      (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) → bound ≤ O.jetOrder → bound ≤ O.taylorOrder →
      ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
        settled.backstep = O.backstep ∧
        ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep →
          closure W.ordinary.larger ⊆ zone →
          AnalyticOperandReadsOnReference V H W (wordInventory Q) W.ordinary.larger reserve reserve0

def WordProbes (H : RegularOperation T coeff) (V : ServedChart C) (N : ℕ) : Prop :=
  ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ), WordProbesAt H V N zone cap

set_option maxHeartbeats 2700000 in
theorem _root_.Hilbert16.CleanRoom.Route.ScheduledSourcedChart.wordProbes
    (old : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (pick : Fin s → Fin v) (atSlot : ∀ i, (Y (pick i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive) (H : RegularOperation T coeff)
    {p : ℝ} (low : 2 < p) (high : p < V.power) (N : ℕ) :
    WordProbes H (V.atPower p low high.le) N := by
  classical
  let all := Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) N
  let Index := {w : ↥all.powerset // SublistClosed w.val}
  let Key := Finset (Fin m) × Finset (Fin m) × Index
  let blank : PacketRequest m n k b := PacketRequest.empty (concentricRoom b one_pos)
  let base (i : Key) := {blank with retainedJoins := i.1}
  let items (i : Key) := { blank with
    retainedJoins := i.2.1
    derivatives := i.2.2.val.val
    derivatives_sublist := i.2.2.property }
  obtain ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, use⟩ :=
    old.analyticProbes close operands pick atSlot positive H low high base items
  refine ⟨zone, cap, max (V.order + 2) bound, reserve, reserve0, opened, centre, pos, ?_⟩
  intro O Q length held jet taylor
  have sub : Q.derivatives ⊆ all := fun w mem =>
    Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ((Finset.le_sup (f := List.length) mem).trans length)
  let i : Key := (O.retainedJoins, Q.retainedJoins,
    ⟨⟨Q.derivatives, Finset.mem_powerset.mpr sub⟩, Q.derivatives_sublist⟩)
  have same : (items i).SameListItems (wordInventory Q) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨W, before, later, back, serve⟩ := use i O (wordInventory Q) rfl same rfl held
    ((le_max_right _ _).trans jet) taylor 0 le_rfl
  exact ⟨W, before, later, back, fun R fits short =>
    serve R fits (short.trans (le_add_of_nonneg_right le_rfl))⟩

#print axioms Hilbert16.CleanRoom.Route.ScheduledSourcedChart.wordProbes

end Hilbert16.CleanRoom.PositiveAnalytic
