import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # Recording a condition on the settled analytic occurrence

The analytic estimate and the additional condition refer to the
same working controls. At an injective append it suffices to read
the unique new occurrence in the selected part of the list.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}

def TrackedFit (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ)
    (good : PacketRequest m n k b → Prop) (O Q : PacketRequest m n k b)
    (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm O Q reserve reserve0 ∧ good (O.withItems Q)

def TrackedWindows (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ) (good : PacketRequest m n k b → Prop) : Prop :=
  ∀ base ask : PacketRequest m n k b,
    ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ O Q : PacketRequest m n k b, O.retainedJoins = base.retainedJoins →
        ask.SameListItems Q → Q.derivatives = ask.derivatives →
        (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
        bound ≤ O.jetOrder → bound ≤ O.taylorOrder → closure O.ordinary.larger ⊆ zone →
        ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j),
          TrackedFit c₀ input H rm V G good (settledControls O side angle pos) Q reserve reserve0

def TrackedListWindow (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ)
    (place : Fin w → Option (Fin v)) (P : Set (Fin w))
    (good : PacketRequest m n k b → Prop) (R₀ : ListRequest m n k w b)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
    (∀ e ∈ P, R.items e = R₀.items e) →
    ∀ O : PacketRequest m n k b, O.retainedJoins = R.controls.retainedJoins →
      (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
      bound ≤ O.jetOrder → bound ≤ O.taylorOrder → closure O.ordinary.larger ⊆ zone →
      ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j), ∀ e ∈ P, place e = none →
        TrackedFit c₀ input H rm V G good (settledControls O side angle pos)
          ((analyticClosure H rm).next (R.member e)) reserve reserve0

variable {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {c₀ : Fin v} {input : Fin s → Fin v} {H : RegularOperation T coeff} {rm : Room T H.domain}

theorem AnalyticWindows.tracked (windows : AnalyticWindows c₀ input H rm V G) :
    TrackedWindows c₀ input H rm V G (fun _ => True) := by
  intro base ask
  obtain ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, read⟩ := windows base ask
  refine ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, ?_⟩
  intro O Q joins same words held jet taylor fit
  obtain ⟨side, angle, low, paid⟩ := read O Q joins same words held jet taylor fit
  exact ⟨side, angle, low, paid, trivial⟩

#print axioms AnalyticWindows.tracked

end Hilbert16.CleanRoom.PositiveAnalytic
