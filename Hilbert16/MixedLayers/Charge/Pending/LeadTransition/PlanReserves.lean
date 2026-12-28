import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.ClockSideWeight
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Clock reserves for each requested transition -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem mem_fold_max_le {α : Type} (f : α → ℝ) (x : α) (l : List α)
    (hx : x ∈ l) : f x ≤ l.foldr (fun a r => max (f a) r) 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- The affine-clock reserve of the working plan applies to the actual budget of every
transition, before choosing a family member or an independent input. -/
theorem planned_clock_reserve (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) :
    4 * (1 + max 0 t.budget) * (1 + 2 * ∑ l : Fin m, |mixedRatioCoeff A l|) ≤
      (X.plan array R').working.minimumSideWeight := by
  let W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have ht' : t ∈ W.transitions := ht
  have hbudget : max 0 t.budget ≤ maxTransitionBudget W :=
    mem_fold_max_le (fun t : TransitionRequest m => max 0 t.budget) t W.transitions ht'
  have hmass : 0 ≤ ∑ l : Fin m, |mixedRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    4 * (1 + max 0 t.budget) * (1 + 2 * ∑ l : Fin m, |mixedRatioCoeff A l|) ≤
        4 * (1 + maxTransitionBudget W) * (1 + 2 * ∑ l : Fin m, |mixedRatioCoeff A l|) := by
      gcongr
    _ ≤ X.sideWeight W := X.clock_sideWeight W
    _ ≤ _ := X.plan_sideWeight array R'

/-- The working plan also pays the real-detuning reserve of each requested transition. -/
theorem planned_detuning_reserve (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) :
    4 * (1 + ∑ l, |clockCoefficients (A.clockExpression 1) l -
      c₀ * clockCoefficients (A.clockExpression 0) l|) /
        (mixedLeadCoeff A * X.detuningRadius t) ≤
      (X.plan array R').working.minimumSideWeight := by
  let W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have ht' : t ∈ W.transitions := ht
  have hfold : X.detuningWeight t ≤ X.detuningSideWeight W :=
    mem_fold_max_le X.detuningWeight t W.transitions ht'
  exact hfold.trans (X.detuning_sideWeight array R')

end Hilbert16.MixedLayers.ChargeLeadTransition
