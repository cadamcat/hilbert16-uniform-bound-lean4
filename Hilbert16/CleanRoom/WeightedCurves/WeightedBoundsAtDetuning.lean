import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartCertificate
/-! # The weighted plan at a selected detuning

The sweeps of the finite request determine its good columns. Bounds at
a smaller detuning apply to every column good at the selected detuning.
Source: `03-separation.tex:149–172`; `08-mixed.tex:1138–1225`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The weighted bounds read a prescribed positive window. A shorter
window may be used when selecting a common column for several packets.
Source: `03-separation.tex:149–172`; `08-mixed.tex:1138–1225`. -/
theorem MixedWeightedChart.plannedBounds_atDetuning_within (X : MixedWeightedChart word A)
    (columns : X.ColumnSweeps) {δ : ℝ} (positive : 0 < δ)
    (width : PacketRequest m n k b → ℝ) (width_pos : ∀ R, 0 < width R) :
    PlannedBoundsWithin X.extension (flagChartRegular X.extension) (X.dispersal X.array rfl).core
      (X.dispersal X.array rfl).plan (fun R _ => (X.goodSweeps columns X.array R).sets δ) width := by
  intro R O refines ι A _ rooms seed
  let detune := min δ (1 / 2)
  obtain ⟨Ev, B, lift, frame, trunc, back, cut, cross, safe⟩ :=
    X.weighted_plannedBounds columns X.array rfl R O refines A rooms seed detune
      (lt_min positive (by norm_num)) (min_le_right _ _) (width O) (width_pos O)
  refine ⟨Ev, B, lift, frame, trunc, back, cut, cross, fun i u start ready good => ?_⟩
  have sub (j : Option (Fin m)) : (X.goodSweeps columns X.array R).sets δ j ⊆
      (X.goodSweeps columns X.array R).sets detune j := by
    cases j <;> intro x hx c hc q <;> exact
      (mul_le_mul_of_nonneg_left (min_le_left δ (1 / 2)) (by norm_num : (0 : ℝ) ≤ 2)).trans (hx c hc q)
  exact safe i u start ready (sub none good.column)
    (fun j hj active v within window => sub (some j) (good.window j hj active v within window))

end Hilbert16.MixedLayers
